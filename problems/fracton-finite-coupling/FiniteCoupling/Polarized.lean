import FiniteCoupling.Interaction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The occupation basis of the residual CAR frame diagonalizes the
interaction. Four linear functionals detect the polarized occupations. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

variable {I J W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

structure Occupations (F : Clifford W (Free I J)) where
  B : OrthonormalBasis (Pattern I J) ℂ W
  atLeft : ∀ x i, F.n (left i) (B x) = (bit (x.2.1 i) : ℂ) • B x
  atRight : ∀ x j, F.n (right j) (B x) = (bit (x.2.2 j) : ℂ) • B x

namespace Occupations
variable {F : Clifford W (Free I J)} (O : Occupations F)
variable (w : I → J → ℝ)

theorem one_edge (x : Pattern I J) (i : I) (j : J) :
    F.edgeEnergy w i j (O.B x) =
      ((if x.2.1 i = x.2.2 j then w i j else 0 : ℝ) : ℂ) • O.B x := by
  simp only [Clifford.edgeEnergy,Clifford.equalBits,smul_apply,add_apply,
    End.mul_apply,sub_apply,End.one_apply,O.atRight,map_sub,map_smul,O.atLeft]
  cases x.2.1 i <;> cases x.2.2 j <;> simp [bit]

theorem diagonal (x : Pattern I J) :
    F.interaction w (O.B x) = (cost w x : ℂ) • O.B x := by
  simp only [Clifford.interaction,LinearMap.sum_apply,O.one_edge,cost,
    Complex.ofReal_sum,Finset.sum_smul]

theorem energy {T : Op W} {m : ℝ}
    (ht : T = (m:ℂ) • (1 : Op W) + F.interaction w) (x : Pattern I J) :
    T (O.B x) = ((m + cost w x : ℝ) : ℂ) • O.B x := by
  rw [ht,add_apply,smul_apply,End.one_apply,O.diagonal,Complex.ofReal_add,add_smul]

theorem trial {T : Op W} {m : ℝ}
    (ht : T = (m:ℂ) • (1 : Op W) + F.interaction w) (b : Bool × Bool) :
    form T (O.B (polarized b)) = m := by
  have he : O.B (polarized b) ∈ Level T m := by
    rw [mem_level,O.energy w ht,cost_polarized,add_zero]
  rw [form_level he,O.B.norm_eq_one,one_pow,mul_one]

end Occupations
end FiniteCoupling
