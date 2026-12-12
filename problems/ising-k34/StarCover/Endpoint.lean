import StarCover.Polynomial
import StarCover.Choices

/-! The distinguished row is affordable at the far endpoint d = 2/ω. -/

namespace StarCover
noncomputable section

theorem end_price {s t m d : ℝ} (ht : 157/800 ≤ t) (hm : t ≤ m)
    (hs : 0 < s) (h' : s < 1) (hd : d*(m*width s t) = 2) :
    d * price s t ≤ ratio s * (2/m) + 4*Real.sqrt (ratio s * (1+d)) := by
  have hp : 0 < t := by linarith
  have hmp : 0 < m := hp.trans_le hm
  have hn := sub_pos.mpr h'
  have hst : 0 < s+t^2 := by positivity
  have hD : 0 < m*s*(s+t^2) := by positivity
  have he : d = 2*t*(1-s)/(m*(s+t^2)) := by
    unfold width at hd
    rw [← mul_assoc, ← mul_div_assoc, div_eq_iff (mul_pos hp hn).ne'] at hd
    rw [eq_div_iff (by positivity)]
    linarith only [hd]
  have hid : (d * price s t - ratio s * (2/m)) * (m*s*(s+t^2)) =
      (1-s^2)*(s-t^2) := by
    rw [he]
    unfold price ratio
    field_simp
    ring
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_right _ hD
  rw [hid]
  rcases le_total s (t^2) with h|h
  · have hh : 0 ≤ 1-s^2 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h)).trans (by positivity)
  have dp : 0 < d := by rw [he]; positivity
  have hR : 0 < ratio s * (1+d) := by unfold ratio; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR.le]
  have hsq : 4^2 * (ratio s * (1+d)) * (m*s*(s+t^2))^2 =
      8*s*(1+s^2)*(s+t^2)*(m^2*(s+t^2) + 2*m*t*(1-s)) := by
    rw [he]
    unfold ratio
    field_simp
    ring
  rw [hsq]
  exact endpoint_quad ht hm h h'.le

namespace Row
variable {t z : ℝ} {p q r : Port} (A : Row t z p q r)

abbrev far := 2/A.ω

theorem far_pos : 0 < A.far := div_pos (by norm_num) A.ω_pos

theorem far_eq : A.far * A.ω = 2 := div_mul_cancel₀ _ A.ω_pos.ne'

theorem far_selection : A.Allowed A.far 2 A.endPoint := A.end_allowed A.far_eq

theorem far_packet :
    ∃ n c, A.Ready A.far 2 (A.value A.far 2 A.endPoint) n c ∧
      c ≤ A.b*A.value A.far 2 A.endPoint + 4*Real.sqrt (A.b*(1+A.far)) := by
  rw [A.value_high A.far_eq.le]
  exact ⟨_,_,A.high_ready A.far_pos (show t ∈ Set.Ioc 0 t from ⟨A.tp,le_rfl⟩)
    (A.end_eq A.far_eq) A.far_eq.le, end_price A.field A.atEnd A.sp A.sl A.far_eq⟩

end Row
end
end StarCover
