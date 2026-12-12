import MaximizerStructure.Energy

/-!
When an entire column, except the diagonal, is constant c,
evaluate its three incident products exactly. Bound the other
products by their arithmetic means of squares.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (I : Market 4) {i j w : Agent 4} {c : ℕ}

theorem star (hcol : ∀ i ∈ tri w, I.cell i w = c) :
    2 * (I.occupancy 2).card + 3*c^2 ≤
      2*c*(∑ j ∈ tri w, I.cell w j) + ∑ i ∈ tri w, I.energy i := by
  let F : Agent 4 → Agent 4 → ℕ :=
    fun i j => if i = w then 2*c*I.cell i j else if j = w then 0 else (I.cell i j)^2
  have hh : ∀ i j, 2 * (I.cell i j * I.cell j i) ≤ F i j + F j i := by
    intro i j
    by_cases hi : i = w
    · subst i
      by_cases hj : j = w
      · subst j
        simp [F]
      · simp only [F,ite_true,if_pos rfl,if_neg hj,hcol _ (mem_tri.mpr hj)]
        exact le_of_eq (by ring)
    by_cases hj : j = w
    · subst j
      simp only [F,ite_true,if_pos rfl,if_neg hi,hcol _ (mem_tri.mpr hi)]
      exact le_of_eq (by ring)
    simp only [F,if_neg hi,if_neg hj]
    exact squares _ _
  have hw : (∑ j, F w j) = 2*c*(∑ j ∈ tri w, I.cell w j) := by
    rw [← add_sum_erase _ _ (mem_univ w),mul_sum]
    simp [F,tri]
  have hi : ∀ i ∈ tri w, (∑ j, F i j) + c^2 = I.energy i := by
    intro i hi
    have hne := mem_tri.mp hi
    rw [← I.energy_univ,← add_sum_erase _ _ (mem_univ w),
      ← add_sum_erase _ (fun j => (I.cell i j)^2) (mem_univ w)]
    have he : (∑ j ∈ tri w, F i j) = ∑ j ∈ tri w, (I.cell i j)^2 := by
      exact sum_congr rfl fun j hj => by simp [F,hne,mem_tri.mp hj]
    change F i w + (∑ j ∈ tri w, F i j) + c^2 = _
    rw [he,hcol _ hi]
    simp [F,hne,tri,add_comm]
  have he : (∑ i ∈ tri w, ((∑ j, F i j) + c^2)) = ∑ i ∈ tri w, I.energy i :=
    sum_congr rfl hi
  rw [sum_add_distrib,sum_const,card_tri] at he
  change (∑ i ∈ tri w, ∑ j, F i j) + 3*c^2 = _ at he
  have hu := I.price F hh
  rw [← add_sum_erase _ _ (mem_univ w),hw] at hu
  change 2 * (I.occupancy 2).card ≤
    2*c*(∑ j ∈ tri w, I.cell w j) + ∑ i ∈ tri w, ∑ j, F i j at hu
  omega

end StableMatching.Market
