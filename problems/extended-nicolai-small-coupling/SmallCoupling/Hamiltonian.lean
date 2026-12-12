import SmallCoupling.Physical
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Spectral and variational formulations of the bottom of the spectrum. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap
open scoped InnerProductSpace

def H (a : Op V) := ac a (star a)

theorem H_self (a : Op V) : IsSelfAdjoint (H a) := by
  rw [IsSelfAdjoint, H, ac, star_add, star_mul, star_mul, star_star]

theorem H_energy (a : Op V) (w : V) : (H a).reApplyInnerSelf w = energy a w := by
  have h : ⟪H a w,w⟫_ℂ = ⟪w,H a w⟫_ℂ := by
    rw [← adjoint_inner_left, ← star_eq_adjoint, H_self a]
  change (⟪H a w,w⟫_ℂ).re = _
  rw [h]
  exact ac_energy _ _

theorem Ground.eigen {a : Op V} {e : ℝ} (h : Ground a e) :
    ∃ w, w ≠ 0 ∧ H a w = (e:ℂ) • w := by
  obtain ⟨w,hw,he⟩ := h.1
  have m : IsMinOn (H a).reApplyInnerSelf (Metric.sphere (0:V) ‖w‖) w := by
    intro x hx
    change (H a).reApplyInnerSelf w ≤ (H a).reApplyInnerSelf x
    rw [H_energy, H_energy, he]
    exact h.2 _ ((mem_sphere_zero_iff_norm.mp hx).trans hw)
  have f := (H_self a).eq_smul_self_of_isLocalExtrOn (Or.inl m.localize)
  have d : (H a).rayleighQuotient w = e := by
    change (H a).reApplyInnerSelf w / ‖w‖^2 = _
    rw [H_energy, hw, he, one_pow, div_one]
  rw [d] at f
  exact ⟨w,fun e => by simp [e] at hw,f⟩

theorem energy_of_eigen {a : Op V} {e : ℝ} {w : V} (he : H a w = (e:ℂ) • w) :
    energy a w = e * ‖w‖^2 := by
  rw [← ac_energy, ← H, he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((e:ℂ) * (‖w‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Ground.lower {a : Op V} {e : ℝ} (h : Ground a e) (w : V) :
    e * ‖w‖^2 ≤ energy a w := by
  by_cases z : w = 0
  · simp [z,energy]
  have hw := h.2 ((‖w‖:ℂ)⁻¹ • w) (norm_smul_inv_norm (𝕜 := ℂ) z)
  have p := norm_pos_iff.mpr z
  simp only [energy, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos p, mul_pow, inv_pow, ← mul_add] at hw
  rw [← div_eq_inv_mul] at hw
  exact (le_div_iff₀ (by positivity : 0 < ‖w‖^2)).mp hw

theorem Ground.nonneg {a : Op V} {e : ℝ} (h : Ground a e) : 0 ≤ e := by
  obtain ⟨w,_,rfl⟩ := h.1
  unfold energy
  positivity

end SmallCoupling
