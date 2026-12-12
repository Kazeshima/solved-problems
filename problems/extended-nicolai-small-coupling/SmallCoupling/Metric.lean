import SmallCoupling.Algebra

/-! Energy as an anticommutator form. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap
open scoped InnerProductSpace

theorem ac_energy (a : Op V) (x : V) :
    (⟪x, ac a (star a) x⟫_ℂ).re = energy a x := by
  rw [ac, add_apply, mul_apply, mul_apply, inner_add_right, Complex.add_re,
    star_eq_adjoint, adjoint_inner_right]
  have h : ⟪x, a (adjoint a x)⟫_ℂ = ⟪adjoint a x, adjoint a x⟫_ℂ :=
    (adjoint_inner_left a _ _).symm
  rw [h, energy, star_eq_adjoint, add_comm]
  exact congrArg₂ HAdd.hAdd (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem energy_one {a : Op V} (h : ac a (star a) = 1) (x : V) :
    energy a x = ‖x‖^2 := by
  rw [← ac_energy, h, one_apply]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem energy_le (a : Op V) (x : V) :
    energy a x ≤ ‖ac a (star a)‖ * ‖x‖^2 := by
  rw [← ac_energy]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (norm_inner_le_norm _ _)
  exact (mul_le_mul_of_nonneg_left ((ac a (star a)).le_opNorm x) (norm_nonneg _)).trans_eq
    (by ring)

theorem norm_le_of_energy {a : Op V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, energy a x ≤ c^2 * ‖x‖^2) : ‖a‖ ≤ c := by
  refine a.opNorm_le_bound hc fun x => ?_
  have h1 := h x
  unfold energy at h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h1

theorem norm_mode {a : Op V} (h : ac a (star a) = 1) : ‖a‖ ≤ 1 :=
  norm_le_of_energy zero_le_one fun x => by rw [energy_one h, one_pow, one_mul]

theorem norm_odd (a : Op V) : ‖a‖ ≤ Real.sqrt ‖ac a (star a)‖ := by
  refine norm_le_of_energy (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (norm_nonneg _)]
  exact energy_le _ _

theorem star_norm (a : Op V) : ‖star a‖ = ‖a‖ := by
  rw [star_eq_adjoint, LinearIsometryEquiv.norm_map]

omit [CompleteSpace V] in
theorem norm_prod {a b : Op V} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
  (norm_mul_le a b).trans (mul_le_one₀ ha (norm_nonneg _) hb)

namespace Chain

variable {n : ℕ} (L : Chain n V)

@[simp] theorem xac (i : ZMod n) : ac (L.x i) (star (L.x i)) = 1 := by simp [L.xd]
@[simp] theorem hac (i : ZMod n) : ac (L.h i) (star (L.h i)) = 1 := by simp [L.hd]

theorem norm_x (i : ZMod n) : ‖L.x i‖ ≤ 1 := norm_mode (L.xac i)
theorem norm_h (i : ZMod n) : ‖L.h i‖ ≤ 1 := norm_mode (L.hac i)
theorem norm_q (i : ZMod n) : ‖L.q i‖ ≤ 1 :=
  norm_prod (norm_prod (L.norm_x _) (L.norm_x _)) (L.norm_h _)
theorem norm_px (i : ZMod n) : ‖L.px i‖ ≤ 1 :=
  norm_prod (by rw [star_norm]; exact L.norm_x _) (L.norm_x _)
theorem norm_ph (i : ZMod n) : ‖L.ph i‖ ≤ 1 :=
  norm_prod (by rw [star_norm]; exact L.norm_h _) (L.norm_h _)
theorem norm_hole (i : ZMod n) : ‖L.hole i‖ ≤ 1 :=
  norm_prod (L.norm_x _) (by rw [star_norm]; exact L.norm_x _)

end Chain
end SmallCoupling
