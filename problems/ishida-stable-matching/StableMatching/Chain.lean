import StableMatching.Wheel
import StableMatching.Support
import StableMatching.Prime

/-!
The chronological profile has no extra states beyond the replay bound.
A partial run containing its latest allowed noninitial event j has
already used j−1 as its blocker and j−n as its previous proposal.
Iterating leaves only an interval of first proposals undecided.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Wheel
variable (W : Wheel) {i j : ℕ} {X : History (W.m+1)}

private theorem previous (hj : W.m+1 ≤ j) (ht : j ≤ W.stop)
    (hx : W.market.Reach X) (sub : X ⊆ W.segment (j+1)) (he : W.event j ∈ X) :
    ∃ Y, W.market.Reach Y ∧ Y ⊆ X ∧ Y ⊆ W.segment j ∧
        W.event (j-1) ∈ Y ∧ W.event (j-(W.m+1)) ∈ Y := by
  obtain ⟨Y, hy, hxy, hn, can⟩ := hx.before he
  have hyj : Y ⊆ W.segment j := by
    intro e ha
    have := sub (hxy ha)
    rw [W.segment_step] at this
    rcases mem_insert.mp this with rfl | h
    · contradiction
    · exact h
  let a := j-(W.m+1)
  have heq : a + (W.m+1) = j := Nat.sub_add_cancel hj
  have ha : a < j := by omega
  have hearlier : W.market.Earlier (W.event a) (W.event j) := by
    constructor
    · apply Fin.ext
      rw [W.row, W.row, ← heq, Nat.add_mod_right]
    · change W.time _ < W.time _
      rw [W.time_event (ha.le.trans ht), W.time_event ht]
      exact ha
  obtain ⟨hay, g, hg, hcol, hlt⟩ := can _ hearlier
  obtain ⟨b, hb, rfl⟩ := W.mem_segment.mp (hyj hg)
  change W.time (W.event a) < W.time (W.event b) at hlt
  rw [W.time_event (ha.le.trans ht), W.time_event (hb.le.trans ht)] at hlt
  have hres : a % W.m = b % W.m :=
    (W.col (ha.trans_le ht)).symm.trans
      ((congrArg Fin.val hcol.symm).trans (W.col (hb.trans_le ht)))
  have hperiod := period hres hlt
  have hprev : b = j-1 := by omega
  exact ⟨Y, hy, hxy, hyj, hprev ▸ hg, hay⟩

theorem forced (hj : W.m ≤ j) (ht : j ≤ W.stop)
    (hx : W.market.Reach X) (sub : X ⊆ W.segment (j+1)) (he : W.event j ∈ X) :
    ∀ i ≤ j, W.m ≤ i ∨ i + (W.m+1) ≤ j → W.event i ∈ X := by
  induction j, hj using Nat.le_induction generalizing X with
  | base =>
    intro i hi h
    rwa [show i = W.m by omega]
  | succ j hj ih =>
    obtain ⟨Y, hy, hxy, hyj, hprev, hfirst⟩ := W.previous (by omega) ht hx sub he
    rw [Nat.add_sub_cancel] at hprev
    intro i hi h
    by_cases hlast : i = j+1
    · rwa [hlast]
    by_cases hnew : i + (W.m+1) = j+1
    · rw [show i = (j+1)-(W.m+1) by omega]
      exact hxy hfirst
    exact hxy (ih (by omega) hy hyj hprev i (by omega) (by omega))

theorem forced_at_stop (hl : 2*W.m ≤ W.stop) (hx : W.market.Reach X) (he : W.event W.stop ∈ X) :
    X = W.segment (W.stop+1) := by
  have hs := W.terminal.contains hx
  apply Subset.antisymm hs
  intro e ha
  obtain ⟨i, hi, rfl⟩ := W.mem_segment.mp ha
  exact W.forced (by omega) (Nat.le_refl _) hx hs he i (by omega) (by omega)

/-- A product cut would allow the last sender to finish with all the
senders on the other side completely absent. -/
theorem prime (hl : 2*W.m ≤ W.stop) : W.market.Prime := by
  intro S hs hu split
  let T := W.segment (W.stop+1)
  have hT : W.market.Reach T := W.terminal.reach
  have he : W.event W.stop ∈ T := W.mem_segment.mpr ⟨_, by omega, rfl⟩
  have all : ∀ p : Agent (W.m+1), ∃ e ∈ T, e.1 = p := by
    intro p
    obtain ⟨e, h, h'⟩ := W.market.first_one p
    exact ⟨e, W.terminal.first_subset h, h'⟩
  by_cases hlast : (W.event W.stop).1 ∈ S
  · have h := split T ∅ hT .start
    rw [filter_empty, union_empty] at h
    have heq := W.forced_at_stop hl h (mem_filter.mpr ⟨he, hlast⟩)
    apply hu
    apply eq_univ_of_forall
    intro p
    obtain ⟨e, he', rfl⟩ := all p
    change e ∈ W.segment (W.stop+1) at he'
    rw [← heq] at he'
    exact (mem_filter.mp he').2
  · have h := split ∅ T .start hT
    rw [filter_empty, empty_union] at h
    have heq := W.forced_at_stop hl h (mem_filter.mpr ⟨he, hlast⟩)
    obtain ⟨p,hp⟩ := hs
    obtain ⟨e, he', rfl⟩ := all p
    change e ∈ W.segment (W.stop+1) at he'
    rw [← heq] at he'
    exact (mem_filter.mp he').2 hp

private theorem box_mem (hi : W.m+1 ≤ i) :
    X ∈ W.market.box (W.segment i) ↔ X ⊆ W.segment i ∧ W.market.Reach X := by
  rw [Market.mem_box, W.first_eq, union_eq_right.mpr (W.segment_mono hi)]

private theorem layer_upper (hj : W.m+1 ≤ j) (ht : j ≤ W.stop) :
    (W.market.box (W.segment (j+1))).card ≤
      (W.market.box (W.segment j)).card + 2^(W.m-(j-W.m)) := by
  let A := W.market.box (W.segment j)
  let B := W.market.box (W.segment (j+1))
  let D := W.segment (j+1)
  let free := (range (W.m-(j-W.m))).image (fun i => W.event (i+(j-W.m)))
  have aux : ∀ X ∈ B \ A, X ⊆ D ∧ D \ X ⊆ free := by
    intro X hx
    obtain ⟨hb, ha⟩ := mem_sdiff.mp hx
    obtain ⟨hsub, hreach⟩ := (W.box_mem (show W.m+1 ≤ j+1 by omega)).mp hb
    have hlast : W.event j ∈ X := by
      by_contra hn
      apply ha
      apply (W.box_mem hj).mpr
      refine ⟨?_, hreach⟩
      intro e he
      have hh := hsub he
      rw [W.segment_step] at hh
      exact (mem_insert.mp hh).resolve_left (fun h => hn (h ▸ he))
    refine ⟨hsub, ?_⟩
    intro e he
    obtain ⟨hd, hn⟩ := mem_sdiff.mp he
    obtain ⟨i, hi, rfl⟩ := W.mem_segment.mp hd
    have hnot : ¬ (W.m ≤ i ∨ i+(W.m+1) ≤ j) :=
      fun h => hn (W.forced (by omega) ht hreach hsub hlast i (by omega) h)
    exact mem_image.mpr ⟨i-(j-W.m), mem_range.mpr (by omega),
      congrArg W.event (by omega)⟩
  have hs : (B \ A).card ≤ free.powerset.card := by
    apply card_le_card_of_injOn (fun X => D \ X)
    · exact fun X hX => mem_powerset.mpr (aux X hX).2
    · intro X hX Y hY heq
      have inv : ∀ X ∈ B \ A, D \ (D \ X) = X := by
        intro X hx
        ext e
        have h : e ∈ X → e ∈ D := fun he => (aux X hx).1 he
        simp only [mem_sdiff]
        tauto
      exact (inv X hX).symm.trans ((congrArg (fun Z => D \ Z) heq).trans (inv Y hY))
  have hfree : free.card ≤ W.m-(j-W.m) :=
    le_trans card_image_le (le_of_eq (card_range _))
  have hcard := card_sdiff_add_card B A
  have hbound : B.card ≤ (B ∪ A).card := card_le_card subset_union_left
  rw [card_powerset] at hs
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hfree
  change B.card ≤ A.card + _
  omega

theorem box_upper (hj : W.m+1 ≤ j) (ht : j ≤ W.stop+1) :
    (W.market.box (W.segment j)).card ≤ bound (W.m+1) (j-(W.m+1)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hsub : W.market.box (W.segment (W.m+1)) ⊆ W.market.first.powerset := by
      intro X hx
      rw [W.first_eq, mem_powerset]
      exact ((W.box_mem (le_refl _)).mp hx).1
    have := card_le_card hsub
    rw [card_powerset, Market.first_card] at this
    rwa [Nat.sub_self, bound]
  | succ j hj ih =>
    have hle := W.layer_upper hj (by omega)
    rw [show j+1-(W.m+1)=j-(W.m+1)+1 by omega, bound,
      show W.m+1-(j-(W.m+1)+2)=W.m-(j-W.m) by omega]
    exact le_trans hle (Nat.add_le_add_right (ih (by omega)) _)

theorem states_bound :
    W.market.states.card = bound (W.m+1) (W.stop+1-(W.m+1)) := by
  have hlow := W.low
  apply le_antisymm
  · have h := W.box_upper (show W.m+1 ≤ W.stop+1 by omega) (le_refl _)
    rwa [W.terminal.box_eq] at h
  · have h := W.terminal.state_lower
    rwa [W.segment_card (le_refl _)] at h

theorem states_eq (hl : 2*W.m ≤ W.stop) :
    W.market.states.card = frontier (W.m+1) (W.stop+1) := by
  rw [W.states_bound, bound_eq_frontier (by omega) (by omega)]

end StableMatching.Wheel
