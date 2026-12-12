import SingularTrace.Diagonal

/-! # The two polynomials in a sum of three projections -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open MirrorSchur (rotate)
namespace Projected

def fval (r : ℝ) := 6*r + r^3
def gval (r : ℝ) := 5*r^2

private theorem complement {A : Mat ι} (a : A.PosSemidef) (ha : A^2 = A) :
    (1-A).PosSemidef := by
  have e : (1-A)ᴴ * (1-A) = 1-A := by
    rw [conjTranspose_sub,conjTranspose_one,a.1.eq,sub_mul,one_mul,mul_sub,mul_one,
      ← sq,ha,sub_self,sub_zero]
  exact e ▸ posSemidef_conjTranspose_mul_self (1-A)

variable {A B C : Mat ι}
variable (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
variable (ha : A^2 = A) (hb : B^2 = B) (hc : C^2 = C)
variable {S : Mat ι} {V : Uni ι} {d : ι → ℝ}

include a b c ha hb hc in
theorem upper (hS : S = sumM A B C) (hV : rotate V S = diagonal (fun i => (d i : ℂ))) :
    ∀ i, d i ≤ 3 := by
  have g : ((1:Mat ι)+1+1-S).PosSemidef := by
    rw [hS,sumM,show (1:Mat ι)+1+1-(A+B+C) = (1-A)+(1-B)+(1-C) by abel]
    exact ((complement a ha).add (complement b hb)).add (complement c hc)
  have e : rotate V ((1:Mat ι)+1+1-S) =
      diagonal (fun i => ((3 : ℂ) - d i)) := by
    have r : rotate V (1+1+1-S) = 1+1+1-rotate V S := by
      simp only [rotate,mul_sub,sub_mul,mul_add,add_mul,mul_one,unitary.coe_star_mul_self]
    rw [r, hV]
    have f : (1:Mat ι)+1+1 = diagonal (fun _ => (3:ℂ)) := by
      rw [← diagonal_one, diagonal_add, diagonal_add]
      funext i
      norm_num
    rw [f, diagonal_sub]
  have z : (rotate V ((1:Mat ι)+1+1-S)).PosSemidef := by
    rw [rotate, Matrix.star_eq_conjTranspose]
    exact g.conjTranspose_mul_mul_same (V : Mat ι)
  rw [e] at z
  intro i
  have zi := (Complex.nonneg_iff.mp (posSemidef_diagonal_iff.mp z i)).1
  norm_num at zi
  exact zi

include ha hb hc in
theorem polynomial_forms (hS : S = sumM A B C) :
    lhs A B C = (6:ℤ) • S + S^3 ∧ rhs A B C = (5:ℤ) • (S^2) := by
  have tri {X : Mat ι} (h : X^2 = X) : X^3 = X := by rw [pow_succ, h, ← sq, h]
  rw [hS,lhs,cubes,tri ha,tri hb,tri hc,rhs,prodM,squares,ha,hb,hc,sq]
  exact ⟨rfl,rfl⟩

theorem rotated_left (hV : rotate V S = diagonal (fun i => (d i : ℂ))) :
    rotate V ((6:ℤ) • S + S^3) = diagonal (fun i => (fval (d i) : ℂ)) := by
  rw [rotate_add,rotate_int,rotate_power,hV,← diagonal_smul,diagonal_pow,diagonal_add]
  apply congrArg diagonal
  funext i
  simp [fval, zsmul_eq_mul]

theorem rotated_right (hV : rotate V S = diagonal (fun i => (d i : ℂ))) :
    rotate V ((5:ℤ) • (S^2)) = diagonal (fun i => (gval (d i) : ℂ)) := by
  rw [rotate_int,rotate_power,hV,diagonal_pow,← diagonal_smul]
  apply congrArg diagonal
  funext i
  simp [gval, zsmul_eq_mul]

end Projected

end
end SingularTrace
