import StateMaximum.Deficit

/-!
For a fixed common leading block W, exactly |S|-|W| active rows
pass W (truncated at zero). Every active pair competing at the
same level forces the less preferred bidder to pass that level.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {H S T W : Finset (Agent n)}
  {X : History n} {p q : Agent n} {e : Event n}

theorem position_pos (e : Event n) : 0 < I.position e :=
  card_pos.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩

theorem position_strict {f : Event n} (he : I.Earlier e f) :
    I.position e < I.position f := by
  apply card_lt_card
  constructor
  · intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← he.1]
    exact (mem_filter.mp hr).2.trans he.2.le
  · intro sub
    have hm := sub (show f.2 ∈ univ.filter (fun r : Agent n => I.ask (f.1,r) ≤ I.ask f)
      from mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
    have h := (mem_filter.mp hm).2
    rw [he.1,Prod.mk.eta] at h
    exact (not_lt_of_ge h) he.2

theorem position_exists (p : Agent n) (r : ℕ) (hr : r < n) :
    ∃ w, I.position (p,w) = r+1 := by
  let f := fun w => I.position (p,w) - 1
  have inj : Function.Injective f := by
    intro w v hwv
    have hw := I.position_pos (p,w)
    have hv := I.position_pos (p,v)
    unfold f at hwv
    rcases lt_trichotomy (I.ask (p,w)) (I.ask (p,v)) with h | h | h
    · have hlt := I.position_strict (e := (p,w)) (f := (p,v)) ⟨rfl,h⟩
      omega
    · exact congrArg Prod.snd (I.ask_inj (e := (p,w)) (f := (p,v)) rfl h)
    · have hlt := I.position_strict (e := (p,v)) (f := (p,w)) ⟨rfl,h⟩
      omega
  have h : univ.image f = range n := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨w,_,rfl⟩ := mem_image.mp ha
      have hw : I.position (p,w) ≤ n := by
        simpa using card_le_univ (univ.filter (fun v => I.ask (p,v) ≤ I.ask (p,w)))
      have hp := I.position_pos (p,w)
      rw [mem_range]
      unfold f
      omega
    · rw [card_range,card_image_of_injective _ inj]
      simp
  have hm : r ∈ univ.image f := h.symm ▸ mem_range.mpr hr
  obtain ⟨w,_,hw⟩ := mem_image.mp hm
  have hp := I.position_pos (p,w)
  unfold f at hw
  exact ⟨w,by omega⟩

/-- Target at one-based position r+1. -/
def target (r : ℕ) (p : Agent n) : Agent n :=
  if hr : r < n then (I.position_exists p r hr).choose else p

theorem target_position (p : Agent n) {r : ℕ} (hr : r < n) :
    I.position (p,I.target r p) = r+1 := by
  rw [target,dif_pos hr]
  exact (I.position_exists p r hr).choose_spec

def priority (r : ℕ) (p : Agent n) := I.keep (p,I.target r p)

theorem priority_inj {r : ℕ} (he : I.target r p = I.target r q)
    (hp : I.priority r p = I.priority r q) : p = q :=
  congrArg Prod.fst (I.keep_inj (e := (p,I.target r p)) (f := (q,I.target r q)) he hp)

variable {I}

theorem Reach.held_position (hx : I.Reach X) (he : e ∈ I.held X) :
    pointers X e.1 = I.position e := by
  apply le_antisymm _ (hx.position_le (held_subset he))
  let R := X.filter (fun f => f.1 = e.1)
  have inj : Set.InjOn Prod.snd (↑R : Set (Event n)) :=
    fun _ ha _ hb h => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  change R.card ≤ _
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro r hr
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
  obtain ⟨hm,hp⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← hp,Prod.mk.eta]
  exact le_of_not_gt fun h => (mem_held.mp he).2 (hx.previous hm e ⟨hp.symm,h⟩).2

theorem Initial.spill_count (hw : I.Initial W) (S : Finset (Agent n)) :
    (S ∩ I.frontier W.card S).card = S.card - W.card := by
  let X := I.run S
  let R := X.image Prod.snd
  let F := (I.held X).filter (fun e => e.2 ∉ W)
  have hx : I.Reach X := (I.run_stopped S).reach
  have hh : I.holders X = S := I.run_holders S
  have h1 : F.image Prod.fst = S ∩ I.frontier W.card S := by
    ext p
    rw [mem_inter,I.mem_frontier]
    constructor
    · intro hp
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
      obtain ⟨he,hr⟩ := mem_filter.mp hf
      have hs : f.1 ∈ S := by rw [← hh]; exact mem_image_of_mem _ he
      refine ⟨hs,?_⟩
      rw [insert_eq_of_mem hs]
      change W.card < pointers X f.1
      rw [hx.held_position he]
      exact lt_of_not_ge (mt hw.position.mp hr)
    · rintro ⟨hs,hle⟩
      rw [insert_eq_of_mem hs] at hle
      rw [← hh] at hs
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
      change W.card < pointers X f.1 at hle
      rw [hx.held_position hf] at hle
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,mt hw.position.mpr (not_le_of_gt hle)⟩,rfl⟩
  have h2 : F.image Prod.snd = R \ W := by
    ext r
    constructor
    · intro hr
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
      obtain ⟨he,hn⟩ := mem_filter.mp hf
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (held_subset he),hn⟩
    · intro hr
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
      obtain ⟨g,hg,hgf⟩ := I.best_at hf
      exact mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hgf.symm ▸ hn⟩,hgf⟩
  have hi : Set.InjOn Prod.fst (↑F : Set (Event n)) :=
    fun _ ha _ hb h => hx.held_row (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  have hj : Set.InjOn Prod.snd (↑F : Set (Event n)) :=
    fun _ ha _ hb h => held_col (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  have hc : R.card = S.card := hx.holders_card.symm.trans (congrArg card hh)
  rw [← h1,card_image_of_injOn hi,← card_image_of_injOn hj,h2]
  by_cases hn : (R \ W).Nonempty
  · obtain ⟨r,hr⟩ := hn
    obtain ⟨hm,hout⟩ := mem_sdiff.mp hr
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
    have hsub : W ⊆ R := by
      intro r hr
      have he := (hx.previous hf (f.1,r) (hw rfl hr hout)).1
      exact mem_image.mpr ⟨_,he,rfl⟩
    rw [card_sdiff hsub,hc]
  · have hsub : R ⊆ W :=
      fun r hr => by_contra fun h => hn ⟨r,mem_sdiff.mpr ⟨hr,h⟩⟩
    have := card_le_card hsub
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

variable (I)

theorem frontier_advance {r : ℕ} (hr : r < n) (hp : p ∈ S ∩ I.frontier r S)
    (hq : q ∈ S ∩ I.frontier r S) (he : I.target r p = I.target r q)
    (hb : I.priority r p < I.priority r q) :
    p ∈ S ∩ I.frontier (r+1) S := by
  obtain ⟨hs,hp⟩ := mem_inter.mp hp
  obtain ⟨ht,hq⟩ := mem_inter.mp hq
  rw [I.mem_frontier,insert_eq_of_mem hs] at hp
  rw [I.mem_frontier,insert_eq_of_mem ht] at hq
  rw [mem_inter,I.mem_frontier,insert_eq_of_mem hs]
  refine ⟨hs,?_⟩
  by_contra h
  have hx := (I.run_stopped S).reach
  have hm : (q,I.target r q) ∈ I.run S :=
    hx.mem_iff_position.mpr (by rw [I.target_position q hr]; exact hq)
  rw [← I.run_holders S] at hs
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
  have hc : I.position f = r+1 := by
    rw [← hx.held_position hf]
    change pointers (I.run S) f.1 > r at hp
    change ¬r+1 < pointers (I.run S) f.1 at h
    omega
  have hs : f = (f.1,I.target r f.1) := by
    rcases lt_trichotomy (I.ask f) (I.ask (f.1,I.target r f.1)) with ht | ht | ht
    · have ht' := I.position_strict (e := f) (f := (f.1,I.target r f.1)) ⟨rfl,ht⟩
      rw [hc,I.target_position _ hr] at ht'
      omega
    · exact I.ask_inj rfl ht
    · have ht' := I.position_strict (e := (f.1,I.target r f.1)) (f := f) ⟨rfl,ht⟩
      rw [hc,I.target_position _ hr] at ht'
      omega
  have he' : (f.1,I.target r f.1) ∈ I.held (I.run S) := hs ▸ hf
  exact (mem_held.mp he').2 ⟨(q,I.target r q),hm,he.symm,hb⟩

end StableMatching.Market
