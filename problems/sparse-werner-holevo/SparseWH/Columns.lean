import SparseWH.DataFive

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable (D : Family) {a b c d e : V} {i j : Idx}

def S (a b : V) := univ.filter (fun i => D.U i a b ≠ 0)

theorem mem (i a b) : i ∈ D.S a b ↔ D.U i a b ≠ 0 := by simp [S]

theorem symm (a b) : D.S a b = D.S b a := by
  ext i
  simp only [mem,(D.good i).symm a b]

theorem zero (h : i ∉ D.S a b) : D.U i a b = 0 := not_ne_iff.mp (mt (D.mem _ _ _).mpr h)

theorem change_side (hi : i ∈ D.S a b) : i ∈ D.S b a := by rwa [D.symm]

theorem weight (i a b) : Complex.normSq (D.U i a b) ≤ 1 := by
  have he : ∑ x, Complex.normSq (D.U i a x) = 1 := by
    have hh := (D.good i).gram a a
    rw [pick_yes rfl] at hh
    simp only [Complex.mul_conj,← Complex.ofReal_sum] at hh
    exact_mod_cast hh
  rw [← he]
  exact single_le_sum (f := fun x => Complex.normSq (D.U i a x))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ b)

theorem enough (hab : a ≠ b) : 3 ≤ (D.S a b).card := by
  have he := D.norm a b hab
  rw [← sum_subset (subset_univ (D.S a b)) (fun i _ h => by simp [D.zero h])] at he
  have hl := sum_le_sum (s := D.S a b) (fun i _ => D.weight i a b)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hl
  by_contra! h
  have h' : ((D.S a b).card : ℝ) ≤ 2 := by exact_mod_cast (show (D.S a b).card ≤ 2 by omega)
  linarith

theorem few (hab : a ≠ b) (T : Finset Idx)
    (h : ∀ i ∈ T, Complex.normSq (D.U i a b)=1) : T.card ≤ 2 := by
  have hl := sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (f := fun i => Complex.normSq (D.U i a b)) (fun _ _ _ => Complex.normSq_nonneg _)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one] at hl
  have he := D.norm a b hab
  by_contra! h'
  have hu : (3:ℝ) ≤ T.card := by exact_mod_cast (show 3 ≤ T.card by omega)
  linarith

theorem together (h : ¬ Same a b c d) (hi : i ∈ D.S a b) (hi' : i ∈ D.S c d) :
    ∃ j, j ≠ i ∧ j ∈ D.S a b ∧ j ∈ D.S c d := by
  by_contra! hn
  have he := D.cols a b c d h
  rw [sum_eq_single i] at he
  · exact mul_ne_zero ((D.mem _ _ _).mp hi) ((map_ne_zero _).mpr ((D.mem _ _ _).mp hi')) he
  · intro j _ hj
    by_cases hj' : j ∈ D.S a b
    · simp [D.zero (hn j hj hj')]
    simp [D.zero hj']
  simp

end Family

end Five

end SparseWH
