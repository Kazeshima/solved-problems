import MaximizerStructure.Shared
import MaximizerStructure.Star

/-!
When three first choices agree, the array row for that triple
costs at most fourteen and has sum at most six. Equality at the
remaining rows forces a constant column, permitting the refined
estimate for the products incident with the triple.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {I : Market 4} {d t p : Agent 4}

theorem common_triple (hc : ∀ q ∈ tri d, I.target 0 q = t) :
    ¬ I.Rich d ∧ (∑ j ∈ tri d, I.cell d j) ≤ 6 := by
  obtain ⟨p,hp,h⟩ := I.one_rank (S := tri d) (card_pos.mp (by simp)) hc
  refine ⟨fun hr => ?_,I.rank_cap (card_tri d) hp h⟩
  have hv : 2 ≤ I.trials (tri d) p := hr.2 p hp
  omega

theorem triple_cap (hc : ∀ q ≠ d, I.target 0 q = t) :
    (I.occupancy 2).card ≤ 31 := by
  obtain ⟨hn,hs⟩ := common_triple (d := d) (fun q hq => hc q (mem_tri.mp hq))
  have hh := I.energy_weak hn
  by_contra! h
  have hr : ∀ i ∈ tri d, I.Rich i := by
    intro i hi
    by_contra hno
    have hu := I.energy_bound
    rw [← add_sum_erase _ _ (mem_univ d)] at hu
    change 2 * (I.occupancy 2).card ≤ I.energy d + ∑ j ∈ tri d, I.energy j at hu
    rw [← add_sum_erase _ I.energy hi] at hu
    have hv : (∑ j ∈ (tri d).erase i, I.energy j) ≤ ∑ _ ∈ (tri d).erase i, 17 :=
      sum_le_sum fun j _ => I.energy_max j
    simp [card_erase_of_mem hi] at hv
    have := I.energy_weak hno
    omega
  have hcol : ∀ i ∈ tri d, I.cell i d = 2 := fun i hi => (hr i hi).singleton hc
  have hu := I.star hcol
  have hv : (∑ j ∈ tri d, I.energy j) ≤ ∑ _ ∈ tri d, 17 :=
    sum_le_sum fun j _ => I.energy_max j
  simp at hv
  omega

theorem common_column (hc : ∀ p, I.target 0 p = t) :
    ∃ w, I.trials univ w = 1 ∧ ∀ i ∈ tri w, I.cell i w = 1 := by
  obtain ⟨w,_,hw⟩ := I.one_rank (S := univ) univ_nonempty (fun p _ => hc p)
  refine ⟨w,hw,?_⟩
  intro i hi
  have hwi := mem_tri.mpr (mem_tri.mp hi).symm
  have hlow := I.trials_pos hwi
  exact le_antisymm ((pointers_mono (I.run_mono (subset_univ (tri i))) w).trans hw.le) hlow

theorem common_cap (hc : ∀ p, I.target 0 p = t) :
    (I.occupancy 2).card ≤ 25 := by
  obtain ⟨w,_,hw⟩ := common_column hc
  have hs := (common_triple (d := w) (fun q _ => hc q)).2
  have hu := I.star hw
  have hv : (∑ j ∈ tri w, I.energy j) ≤ ∑ _ ∈ tri w, 14 :=
    sum_le_sum fun j _ => I.energy_weak (common_triple (fun q _ => hc q)).1
  simp at hv
  omega

theorem common_close (hc : ∀ p, I.target 0 p = t)
    (hbig : 24 ≤ (I.occupancy 2).card) {w : Agent 4}
    (hw : ∀ i ∈ tri w, I.cell i w = 1) (hi : p ∈ tri w) :
    ∃ j, I.cell p j = 3 := by
  by_contra hn
  have hp : (∑ j ∈ (tri p).erase w, (I.cell p j)^2) ≤ ∑ _ ∈ (tri p).erase w, 4 := by
    apply sum_le_sum
    intro j _
    have h := I.cell_max p j
    have hne : I.cell p j ≠ 3 := fun he => hn ⟨j,he⟩
    exact Nat.pow_le_pow_left (by omega : I.cell p j ≤ 2) 2
  have hwp := mem_tri.mpr (mem_tri.mp hi).symm
  simp [card_erase_of_mem hwp] at hp
  have hpe : I.energy p ≤ 9 := by
    rw [energy,← add_sum_erase _ _ hwp,hw p hi]
    omega
  have hs := (common_triple (d := w) (fun q _ => hc q)).2
  have hu := I.star hw
  rw [← add_sum_erase _ I.energy hi] at hu
  have hv : (∑ j ∈ (tri w).erase p, I.energy j) ≤ ∑ _ ∈ (tri w).erase p, 14 :=
    sum_le_sum fun j _ => I.energy_weak (common_triple (fun q _ => hc q)).1
  simp [card_erase_of_mem hi] at hv
  omega

end StableMatching.Market
