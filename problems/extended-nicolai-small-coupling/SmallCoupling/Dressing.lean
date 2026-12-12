import SmallCoupling.Density
import SmallCoupling.Taylor

/-! Converting cancellation through first order into a uniform energy bound. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

theorem energy_stable {a b : Op V} {w : V} (hw : ‖w‖ = 1)
    (hx : b w = 0) (hy : star b w = 0) : energy a w ≤ 2*‖a-b‖^2 := by
  have p := (a-b).le_opNorm w
  rw [sub_apply, hx, sub_zero, hw, mul_one] at p
  have q := (star (a-b)).le_opNorm w
  rw [star_norm, star_sub, sub_apply, hy, sub_zero, hw, mul_one] at q
  unfold energy
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) p _) (pow_le_pow_left₀ (norm_nonneg _) q _)

theorem rotated_energy {K : Op V} (h : star K = -K) (a : Op V) (t : ℝ) (w : V) :
    energy a (unit K t w) = energy (rotate K a t) w := by
  have h' : star (-K) = - - K := by rw [star_neg, h]
  rw [energy, energy, rotate_star h]
  simp only [rotate, mul_apply, unit_norm h']

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

/-- A local even generator and a normalized vector, before dressing. -/
structure Trial where
  K : Op V
  w : V
  norm : ‖w‖ = 1
  skew : star K = -K
  localSize : L.Bound false K 1 1 4
  cubic : L.Q₀ w = 0
  creation : star L.Q₀ w = 0
  first : (L.U + comm L.Q₀ K) w = 0
  adj : star (L.U + comm L.Q₀ K) w = 0

namespace Trial

variable {L} (T : L.Trial)

theorem linear : ‖comm L.U T.K‖ ≤ 102 * Real.sqrt n := by
  apply (L.uniform.bracket T.localSize).estimate.trans
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem quadratic : ‖comm (comm L.Q₀ T.K) T.K‖ ≤ 12626 * Real.sqrt n := by
  apply ((L.interaction.bracket T.localSize).bracket T.localSize).estimate.trans
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) n]

include T in
theorem upper (g : ℝ) :
    ∃ v, ‖v‖ = 1 ∧ energy (L.Q g) v ≤ 83000000 * n * g^4 := by
  let R := rotate (g • T.K) (L.Q g) 1
  let A := L.Q₀ + g • (L.U + comm L.Q₀ T.K)
  have f : A T.w = 0 := by
    unfold A
    rw [add_apply, smul_apply, T.cubic, T.first, smul_zero, zero_add]
  have z : star A T.w = 0 := by
    unfold A
    rw [star_add, star_smul, add_apply, smul_apply, T.creation, T.adj,
      smul_zero, zero_add]
  have er : ‖R-A‖ ≤ g^2 * (6415 * Real.sqrt n) := by
    apply (rotate_remainder T.skew L.Q₀ L.U g).trans
    exact mul_le_mul_of_nonneg_left (by linarith [T.linear, T.quadratic]) (sq_nonneg _)
  refine ⟨unit (g • T.K) 1 T.w, (unit_norm (skew_mul T.skew g) _ _).trans T.norm, ?_⟩
  rw [rotated_energy (skew_mul T.skew g)]
  apply (energy_stable T.norm f z).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) er 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [show 0 ≤ (n:ℝ)*g^4 by positivity]

end Trial
end Chain
end SmallCoupling
