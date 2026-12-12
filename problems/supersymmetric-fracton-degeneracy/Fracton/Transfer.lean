import Fracton.Block
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! The two-mode transfer operator of the 2×2×2 cube. -/

noncomputable section
namespace Fracton.Cube
open Module LinearMap Submodule Block

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Coordinates are in the order (b,f) = 00, 01, 10, 11. -/
def transfer (g : ℝ) : Op (Quad V) where
  toFun := fun x => quad ((g:ℂ) • x.fst.fst - x.snd.snd) ((g:ℂ) • x.fst.snd)
    ((g:ℂ) • x.snd.fst) ((g:ℂ) • x.snd.snd)
  map_add' := by intro x y; apply quad_ext <;> simp [quad,smul_add,sub_add_sub_comm]
  map_smul' := by intro c x; apply quad_ext <;> simp [quad,smul_sub,smul_comm (g:ℂ) c]

def residual (R : Op V) : Op (Quad V) where
  toFun := fun x => quad (R x.fst.snd) 0 (-R x.snd.snd) 0
  map_add' := by intro x y; apply quad_ext <;> simp [quad,neg_add,add_comm]
  map_smul' := by intro c x; apply quad_ext <;> simp [quad]

def active (g : ℝ) (R : Op V) := differential (transfer g) (residual R)

theorem real_norm (g : ℝ) (x : V) : ‖(g:ℂ) • x‖^2 = g^2 * ‖x‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem real_norm_sub (g h : ℝ) (x y : V) :
    ‖(g:ℂ) • x - (h:ℂ) • y‖^2 = g^2 * ‖x‖^2 - 2*g*h*(inner (𝕜 := ℂ) x y).re + h^2 * ‖y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),real_norm,real_norm,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  change _ - 2*Complex.re ((g:ℂ)*((h:ℂ)*inner (𝕜 := ℂ) x y)) + _ = _
  simp [Complex.mul_re]
  ring

variable {g r : ℝ}

theorem completion (hg : g^2 = r^2+r) (x : Quad V) :
    r*(‖transfer g x‖^2 - r^2*‖x‖^2) =
      ‖(r:ℂ) • x.fst.fst - (g:ℂ) • x.snd.snd‖^2 +
      r^2 * (‖x.fst.snd‖^2 + ‖x.snd.fst‖^2) := by
  have he : ‖(g:ℂ) • x.fst.fst - x.snd.snd‖^2 = g^2*‖x.fst.fst‖^2 -
      2*g*(inner (𝕜 := ℂ) x.fst.fst x.snd.snd).re + ‖x.snd.snd‖^2 := by
    simpa using real_norm_sub g 1 x.fst.fst x.snd.snd
  simp only [WithLp.prod_norm_sq_eq_of_L2,transfer,LinearMap.coe_mk,AddHom.coe_mk,
    quad,pair_fst,pair_snd,he,real_norm,real_norm_sub,hg]
  ring

theorem data (hg : g^2 = r^2+r) (hr : 0 < r) (R : Op V) :
    Data (transfer g) (residual R) (r^2) := by
  constructor
  · intro x
    apply quad_ext <;> simp [residual,quad]
  · intro x
    apply quad_ext <;> simp [residual,transfer,quad]
  · exact sq_pos_of_pos hr
  · intro x
    have e := completion hg x
    have h : 0 ≤ r * (‖transfer g x‖^2 - r^2*‖x‖^2) := by rw [e]; positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hr)

variable [FiniteDimensional ℂ V]

theorem transfer_adj (g : ℝ) (x : Quad V) :
    adjoint (transfer g) x = quad ((g:ℂ) • x.fst.fst) ((g:ℂ) • x.fst.snd)
      ((g:ℂ) • x.snd.fst) ((g:ℂ) • x.snd.snd - x.fst.fst) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,quad,pair_fst,pair_snd,
    WithLp.prod_inner_apply,inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    Complex.conj_ofReal]
  ring

theorem residual_adj (R : Op V) (x : Quad V) :
    adjoint (residual R) x =
      quad 0 (adjoint R x.fst.fst) 0 (-adjoint R x.snd.fst) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp [residual,quad,adjoint_inner_right]

end Fracton.Cube
