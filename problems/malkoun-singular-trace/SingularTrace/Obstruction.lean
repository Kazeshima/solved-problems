import SingularTrace.Target

/-! # The smaller singular value can decrease even when the sum is scalar -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

namespace Obstruction
abbrev M := Mat (Fin 2)
def A : M := !![1,1;1,2]
def B : M := !![1,-1;-1,2]
def C : M := diagonal ![5,3]

private theorem pd {U R : M} (e : Uᴴ * U = R) (h : U.det = 1) : R.PosDef := by
  have v : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [h]; exact isUnit_one)
  have p := PosDef.one.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit v)
  simpa only [mul_one,e] using p

set_option maxHeartbeats 1500000 in
theorem concrete :
    A.PosDef ∧ B.PosDef ∧ C.PosDef ∧ sumM A B C = (7 : M) ∧
    lhs A B C = diagonal ![1153,661] ∧ rhs A B C = diagonal ![1015,665] := by
  have a : A.PosDef := by
    refine pd (U := !![1,1;0,1]) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two]
    · norm_num [Matrix.det_fin_two]
  have b : B.PosDef := by
    refine pd (U := !![1,-1;0,1]) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two]
    · norm_num [Matrix.det_fin_two]
  have c : C.PosDef := by
    rw [C, posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Complex.pos_iff]
  have s : sumM A B C = diagonal ![7,7] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sumM,A,B,C,diagonal_apply]
  have e : diagonal ![7,7] = (7 : M) := by
    change diagonal ![7,7] = diagonal (fun _ : Fin 2 => (7:ℂ))
    apply congrArg diagonal
    funext i; fin_cases i <;> rfl
  refine ⟨a,b,c,s.trans e,?_,?_⟩
  · rw [lhs,s, show ((6:ℤ) • cubes A B C) = cubes A B C + cubes A B C + cubes A B C +
        cubes A B C + cubes A B C + cubes A B C by abel]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [cubes,A,B,C,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,diagonal_apply, Matrix.smul_apply]
  · rw [rhs,show ((5:ℤ) • prodM A B C) = prodM A B C + prodM A B C + prodM A B C +
        prodM A B C + prodM A B C by abel,prodM,s]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [squares,A,B,C,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,diagonal_apply, Matrix.smul_apply]

end Obstruction

end
end SingularTrace
