import StateMaximum.Designations
import StateMaximum.Record

/-!
For any nonempty restriction, its final occupied receivers admit
an injective assignment with a distinguished one-offer receiver.
A known leading segment in a set W restricts the possible ranks.
In particular, to advance strictly past the first outside receiver
requires a *different* occupied outside receiver other than the
one-offer receiver. These are the constraints used in the slot scan.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {S W : Finset (Agent n)}
  {p r : Agent n} {q : ℕ}

/-- An assignment and a designated receiver that received only one offer. -/
structure Slots (S : Finset (Agent n)) where
  dest : Agent n → Agent n
  last : Agent n
  held : ∀ p ∈ S, (p,dest p) ∈ I.held (I.run S)
  one : ∀ e ∈ I.run S, e.2 = last → dest e.1 = last
  used : last ∈ S.image dest

theorem slots_exist (hs : S.Nonempty) : Nonempty (I.Slots S) := by
  have hh : ∀ p, ∃ r : Agent n, p ∈ S → (p,r) ∈ I.held (I.run S) := by
    intro p
    by_cases hp : p ∈ S
    · have h : p ∈ I.holders (I.run S) := by rwa [I.run_holders]
      obtain ⟨⟨a,r⟩,ha,hp'⟩ := mem_image.mp h
      exact ⟨r,fun _ => by rw [← hp']; exact ha⟩
    · exact ⟨p,fun h => False.elim (hp h)⟩
  choose d hd using hh
  obtain ⟨e,he,hu⟩ := I.single_offer hs
  have hp : e.1 ∈ S := by rw [← I.run_holders S]; exact mem_image_of_mem _ he
  have hdest : d e.1 = e.2 :=
    congrArg Prod.snd ((I.run_stopped S).reach.held_row (hd e.1 hp) he rfl)
  refine ⟨⟨d,e.2,hd,?_,mem_image.mpr ⟨_,hp,hdest⟩⟩⟩
  intro f hf hfe
  rwa [hu f hf hfe]

variable {I}

namespace Slots

variable (T : I.Slots S)

def receivers : Finset (Agent n) := S.image T.dest

def ordinaryOutside (W : Finset (Agent n)) : Finset (Agent n) :=
  (T.receivers.erase T.last) \ W

theorem injective : Set.InjOn T.dest (↑S) := by
  intro i hi j hj h
  exact congrArg Prod.fst (held_col (T.held i hi) (T.held j hj) h)

@[simp] theorem size : T.receivers.card = S.card :=
  card_image_of_injOn T.injective

theorem held_rank (hp : p ∈ S) : I.trials S p = I.position (p,T.dest p) :=
  (I.run_stopped S).reach.held_position (T.held p hp)

theorem occupied : T.receivers = (I.run S).image Prod.snd := by
  refine eq_of_subset_of_card_le ?_ (by rw [T.size,I.addressed_card])
  intro r hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact mem_image_of_mem Prod.snd (held_subset (T.held i hi))

theorem addressed (hr : I.position (p,r) ≤ I.trials S p) :
    r ∈ T.receivers ∧ (r = T.last → T.dest p = T.last) := by
  have hm : (p,r) ∈ I.run S := (I.run_stopped S).reach.mem_iff_position.mpr hr
  rw [T.occupied]
  exact ⟨mem_image_of_mem Prod.snd hm,T.one (p,r) hm⟩

theorem forced_first (hp : p ∈ S) (hr : I.position (p,r) = 1) :
    r ∈ T.receivers ∧ (r = T.last → T.dest p = T.last) :=
  T.addressed (hr.le.trans (I.trials_pos hp))

theorem last_unique (hp : p ∈ S) {a : Agent n} (ha : a ∈ S)
    (hp' : I.position (p,T.last) = 1) (ha' : I.position (a,T.last) = 1) :
    p = a :=
  T.injective hp ha (((T.forced_first hp hp').2 rfl).trans
    ((T.forced_first ha ha').2 rfl).symm)

theorem other_rank (hne : T.dest p ≠ T.last) :
    I.trials S p ≤ S.card - 1 := by
  let R := (I.run S).filter (fun e => e.1 = p)
  have hinj : Set.InjOn Prod.snd (↑R : Set (Event n)) := by
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  have hs : R.image Prod.snd ⊆ T.receivers.erase T.last := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨he,hp⟩ := mem_filter.mp he
    refine mem_erase.mpr ⟨fun h => hne (hp ▸ T.one e he h),?_⟩
    rw [T.occupied]
    exact mem_image_of_mem _ he
  have hc := card_le_card hs
  rw [card_image_of_injOn hinj,card_erase_of_mem (show T.last ∈ T.receivers from T.used),T.size] at hc
  exact hc

/-- A row whose first q entries lie in W, with the next entry outside W
if there is one. No information is required about later entries. -/
def PrefixKnown (I : Market n) (W : Finset (Agent n)) (p : Agent n) (q : ℕ) :=
  ∀ r, I.position (p,r) ≤ q + 1 → (I.position (p,r) ≤ q ↔ r ∈ W)

/-- Every named set W determines such a prefix, possibly empty. -/
theorem known_exists (I : Market n) (W : Finset (Agent n)) (p : Agent n) :
    ∃ q ≤ W.card, PrefixKnown I W p q := by
  by_cases hw : W = univ
  · subst W
    refine ⟨n,by simp,fun r _ => ?_⟩
    exact iff_of_true (I.position_le_size (p,r)) (mem_univ _)
  have hn : (univ \ W).Nonempty := sdiff_nonempty.mpr
    (fun hs => hw (Subset.antisymm (subset_univ W) hs))
  obtain ⟨r,hr,hmin⟩ := exists_min_image (univ \ W) (fun v => I.position (p,v)) hn
  let q := I.position (p,r) - 1
  have hp := I.position_pos (p,r)
  have he : I.position (p,r) = q + 1 := by unfold q; omega
  have ht := I.position_le_size (p,r)
  have hknown : PrefixKnown I W p q := by
    intro v hv
    constructor
    · intro h
      by_contra hx
      have hh := hmin v (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
      change I.position (p,r) ≤ I.position (p,v) at hh
      omega
    · intro hx
      by_contra h
      have he' : I.position (p,v) = q+1 := by omega
      have heq : r = v := (I.target_of_position he).symm.trans (I.target_of_position he')
      exact (mem_sdiff.mp hr).2 (heq.symm ▸ hx)
  let f := fun i => I.target i p
  have hi : Set.InjOn f (↑(range q)) := by
    intro i hi j hj hij
    have hu := mem_range.mp hi
    have hv := mem_range.mp hj
    have e1 := I.target_position p (r := i) (by omega)
    have e2 := I.target_position p (r := j) (by omega)
    unfold f at hij
    rw [hij,e2] at e1
    omega
  have hs : (range q).image f ⊆ W := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hu := mem_range.mp hi
    have hpos : I.position (p,f i) = i+1 := I.target_position p (by omega)
    exact (hknown _ (by omega)).mp (by omega)
  have hc := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at hc
  exact ⟨q,hc,hknown⟩

theorem known_positive (hknown : PrefixKnown I W p q) (hn : 0 < n)
    (hfirst : I.target 0 p ∈ W) : 0 < q := by
  have he := I.target_position p hn
  have h := (hknown _ (by omega : I.position (p,I.target 0 p) ≤ q+1)).mpr hfirst
  omega

theorem named_rank (hp : p ∈ S) (hknown : PrefixKnown I W p q)
    (hm : T.dest p ∈ W) :
    I.trials S p ≤ q ∨ q + 2 ≤ I.trials S p := by
  rw [T.held_rank hp]
  by_cases hu : I.position (p,T.dest p) ≤ q+1
  · exact Or.inl ((hknown _ hu).mpr hm)
  · omega

theorem outside_rank (hp : p ∈ S) (hknown : PrefixKnown I W p q)
    (hm : T.dest p ∉ W) : q+1 ≤ I.trials S p := by
  rw [T.held_rank hp]
  exact Nat.lt_of_not_ge (fun h => hm ((hknown _ (h.trans (Nat.le_succ q))).mp h))

theorem past_gap (hp : p ∈ S) (hknown : PrefixKnown I W p q)
    (hh : q + 2 ≤ I.trials S p) :
    ∃ r ∈ T.ordinaryOutside W, r ≠ T.dest p := by
  have hc : S.card ≤ n := by simpa using card_le_univ S
  have ht := I.trials_le S p
  obtain ⟨r,hr⟩ := I.position_exists p q (by omega)
  obtain ⟨hm,hu⟩ := T.addressed (show I.position (p,r) ≤ I.trials S p by omega)
  have hne : r ≠ T.dest p := by
    intro he
    rw [he,← T.held_rank hp] at hr
    omega
  have hw : r ∉ W := fun hw => by have := (hknown _ hr.le).mpr hw; omega
  exact ⟨r,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hne (h.trans (hu h).symm),hm⟩,hw⟩,hne⟩

end Slots
end StableMatching.Market
