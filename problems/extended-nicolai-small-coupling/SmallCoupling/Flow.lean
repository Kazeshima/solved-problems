import SmallCoupling.Metric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-! Conjugation by a finite unitary and explicit Taylor bounds. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open NormedSpace ContinuousLinearMap Set
open scoped InnerProductSpace

def unit (K : Op V) (t : ℝ) := exp ℝ (t • K)

def rotate (K a : Op V) (t : ℝ) := unit (-K) t * a * unit K t

variable {K : Op V}

theorem unit_star (h : star K = -K) (t : ℝ) :
    star (unit K t) = unit (-K) t := by
  rw [unit, star_exp, star_smul, star_trivial, h, unit]

theorem unit_cancel (K : Op V) (t : ℝ) : unit (-K) t * unit K t = 1 := by
  rw [unit, unit, smul_neg,
    ← exp_add_of_commute (Commute.refl (t • K)).neg_left, neg_add_cancel, exp_zero]

theorem unit_norm (h : star K = -K) (t : ℝ) (v : V) : ‖unit K t v‖ = ‖v‖ := by
  have inv : star (unit K t) (unit K t v) = v := by
    rw [unit_star h, ← mul_apply, unit_cancel, one_apply]
  rw [star_eq_adjoint] at inv
  have e : ‖unit K t v‖^2 = ‖v‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v,
      ← adjoint_inner_right (unit K t), inv]
  nlinarith [norm_nonneg (unit K t v), norm_nonneg v]

theorem rotate_le (h : star K = -K) (a : Op V) (t : ℝ) : ‖rotate K a t‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h' : star (-K) = - - K := by rw [star_neg, h]
  rw [rotate, mul_apply, mul_apply, unit_norm h']
  exact (a.le_opNorm _).trans_eq (by rw [unit_norm h])

theorem rotate_star (h : star K = -K) (a : Op V) (t : ℝ) :
    star (rotate K a t) = rotate K (star a) t := by
  rw [rotate, star_mul, star_mul, unit_star h, ← unit_star h,
    star_star, ← mul_assoc, rotate, unit_star h]

omit [CompleteSpace V] in
theorem rotate_zero (a K : Op V) : rotate K a 0 = a := by
  simp [rotate, unit]

theorem rotate_derivative (K a : Op V) (t : ℝ) :
    HasDerivAt (rotate K a) (rotate K (comm a K) t) t := by
  have h : HasDerivAt (unit (-K)) (unit (-K) t * -K) t :=
    hasDerivAt_exp_smul_const (-K) t
  have j : HasDerivAt (unit K) (K * unit K t) t :=
    hasDerivAt_exp_smul_const' K t
  convert (h.mul_const a).mul j using 1
  unfold rotate comm
  noncomm_ring

end SmallCoupling
