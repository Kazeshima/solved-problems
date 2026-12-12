import StableMatching.States
import StableMatching.Sparse

/-!
Run serial deferred acceptance with any set of unrestricted proposers.
Other proposers stop at individual nonnegative caps. A stopped history
contains every reachable history satisfying those caps.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e : Event n} {X Y : History n}
  {p : Agent n} {H S : Finset (Agent n)} {c : Agent n → ℕ}

def holders (X : History n) : Finset (Agent n) := (I.held X).image Prod.fst

/-- Only proposers outside `H` are capped. -/
def Within (H : Finset (Agent n)) (c : Agent n → ℕ) (X : History n) : Prop :=
  ∀ p, p ∉ H → pointers X p ≤ c p

structure Stopped (H : Finset (Agent n)) (c : Agent n → ℕ) (X : History n) : Prop where
  reach : I.Reach X
  bound : Within H c X
  done : ∀ {e}, e ∉ X → I.Ready X e → e.1 ∉ H ∧ c e.1 ≤ pointers X e.1

variable {I}

theorem mem_states : X ∈ I.states ↔ I.Reach X := by
  simp [states]

theorem Reach.holders_card (hx : I.Reach X) :
    (I.holders X).card = (X.image Prod.snd).card := by
  unfold holders
  rw [card_image_of_injOn (fun _ ha _ hb hp => hx.held_row ha hb hp), held_size]

theorem Reach.holders_mono (hx : I.Reach X) (hy : I.Reach Y) (sub : X ⊆ Y) :
    (I.holders X).card ≤ (I.holders Y).card := by
  rw [hx.holders_card,hy.holders_card]
  exact card_le_card (image_subset_image sub)

theorem pointers_mono (sub : X ⊆ Y) (p : Agent n) : pointers X p ≤ pointers Y p :=
  card_le_card (filter_subset_filter _ sub)

theorem pointers_pos : 0 < pointers X p ↔ p ∈ X.image Prod.fst := by
  simp [pointers, card_pos, Finset.Nonempty]

theorem holder_pos (hp : p ∈ I.holders X) : 0 < pointers X p := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact pointers_pos.mpr (mem_image_of_mem _ (held_subset he))

theorem Reach.pointers_le (hx : I.Reach X) (p : Agent n) :
    pointers X p ≤ (I.holders X).card := by
  rw [hx.holders_card]
  unfold pointers
  have inj : Set.InjOn Prod.snd (↑(X.filter (fun f => f.1 = p)) : Set (Event n)) := by
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_image (filter_subset _ _))

theorem Reach.missing (hy : I.Reach Y) (hne : ¬ Y ⊆ X) :
    ∃ e ∈ Y, e ∉ X ∧ I.Ready X e := by
  induction hy with
  | start => exact False.elim (hne (empty_subset _))
  | @step Y e _ _ can ih =>
    by_cases h : Y ⊆ X
    · exact ⟨e,mem_insert_self _ _, fun he => hne (insert_subset he h),can.mono h⟩
    · obtain ⟨a,ha,han,hcan⟩ := ih h
      exact ⟨a,mem_insert_of_mem ha,han,hcan⟩

theorem Reach.missing_lt (hx : I.Reach X) (hy : I.Reach Y) (hn : e ∉ X) (he : e ∈ Y) :
    pointers X e.1 < pointers Y e.1 := by
  let row : Event n → Prop := fun a => a.1 = e.1
  have sub : insert e (X.filter row) ⊆ Y.filter row := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_filter.mpr ⟨he,rfl⟩
    obtain ⟨hfx,hp⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨?_,hp⟩
    rcases lt_trichotomy (I.ask f) (I.ask e) with h | h | h
    · exact (hy.previous he f ⟨hp,h⟩).1
    · exact False.elim (hn (I.ask_inj hp h ▸ hfx))
    · exact False.elim (hn (hx.previous hfx e ⟨Eq.symm hp,h⟩).1)
  have hc := card_le_card sub
  rw [card_insert_of_not_mem (by simp [hn])] at hc
  exact hc

theorem Reach.enable (hx : I.Reach X) (hp : p ∉ I.holders X) :
    ∃ e, e.1 = p ∧ e ∉ X ∧ I.Ready X e := by
  let R : History n := univ.filter (fun e => e.1 = p ∧ e ∉ X)
  have hr : R.Nonempty := by
    by_contra hn
    have hc : ∀ r : Agent n, ∃ e ∈ X, e.2 = r := by
      intro r
      refine ⟨(p,r),?_,rfl⟩
      exact by_contra (fun he => hn ⟨(p,r),mem_filter.mpr ⟨mem_univ _,rfl,he⟩⟩)
    exact hp (mem_image.mpr (hx.rows_if_covered hc p))
  obtain ⟨e,he,hmin⟩ := exists_min_image R I.ask hr
  obtain ⟨hep,hn⟩ := (mem_filter.mp he).2
  refine ⟨e,hep,hn,(hx.ready_iff hn).mpr ⟨?_,?_⟩⟩
  · intro f hf
    by_contra hnf
    exact (not_lt_of_ge (hmin f (mem_filter.mpr
      ⟨mem_univ _,hf.1.trans hep,hnf⟩))) hf.2
  · exact fun f hf hfp => hp (mem_image.mpr ⟨f,hf,hfp.trans hep⟩)

theorem stopped_exists (I : Market n) (H : Finset (Agent n)) (c : Agent n → ℕ) :
    ∃ X, I.Stopped H c X := by
  let V := I.states.filter (Within H c)
  have h0 : ∅ ∈ V := mem_filter.mpr
    ⟨mem_states.mpr .start,by simp [Within,pointers]⟩
  obtain ⟨X,hx,hmax⟩ := exists_max_image V card ⟨_,h0⟩
  obtain ⟨hs,hb⟩ := mem_filter.mp hx
  have hr := mem_states.mp hs
  refine ⟨X,hr,hb,?_⟩
  intro e hn he
  by_contra bad
  have hv : insert e X ∈ V := by
    refine mem_filter.mpr ⟨mem_states.mpr (.step hr hn he),?_⟩
    intro p hp
    rw [pointers_step hn]
    by_cases h : e.1 = p
    · subst p
      simp only [if_true]
      exact lt_of_not_ge (fun hle => bad ⟨hp,hle⟩)
    · simpa [h] using hb p hp
  have hle := hmax _ hv
  rw [card_insert_of_not_mem hn] at hle
  omega

theorem Stopped.contains (hx : I.Stopped H c X) (hy : I.Reach Y) (hb : Within H c Y) :
    Y ⊆ X := by
  by_contra hn
  obtain ⟨e,he,hn,hr⟩ := hy.missing hn
  obtain ⟨hp,hle⟩ := hx.done hn hr
  exact (not_lt_of_ge (le_trans (hb e.1 hp) hle)) (hx.reach.missing_lt hy hn he)

theorem Stopped.holds (hx : I.Stopped H c X) : H ⊆ I.holders X := by
  intro p hp
  by_contra hn
  obtain ⟨e,he,hn,hr⟩ := hx.reach.enable hn
  exact (hx.done hn hr).1 (he.symm ▸ hp)

theorem Stopped.filled (hx : I.Stopped H c X) (hp : p ∉ I.holders X) :
    pointers X p = c p := by
  obtain ⟨e,he,hn,hr⟩ := hx.reach.enable hp
  subst p
  exact le_antisymm (hx.bound _ (hx.done hn hr).1) (hx.done hn hr).2

theorem Reach.stopped (hx : I.Reach X) : I.Stopped (I.holders X) (pointers X) X := by
  refine ⟨hx,fun _ _ => le_rfl,?_⟩
  intro e hn hr
  refine ⟨?_,le_rfl⟩
  intro hp
  obtain ⟨f,hf,hfe⟩ := mem_image.mp hp
  exact ((hx.ready_iff hn).mp hr).2 f hf hfe

end StableMatching.Market
