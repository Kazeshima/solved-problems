import NextMoment.Magnetization

/-! Reading the two consecutive coefficients and the correction from changing the variable. -/

namespace NextMoment
noncomputable section
namespace HighField
open PowerSeries Finset
variable {P Q : Series} {n i d : ℕ}

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def readout (n : ℕ) (P : Series) :=
  coeff ℝ n (plus^(2*(n+1)) * P)

theorem readout_zero (h : X^(d+1) ∣ P) : readout d P = 0 :=
  X_pow_dvd_iff.mp (dvd_mul_of_dvd_right h _) _ (by omega)

theorem readout_first (h : X^d ∣ P) : readout d P = coeff ℝ d P := by
  obtain ⟨Q,rfl⟩ := h
  rw [readout,mul_comm (X^d) Q,← mul_assoc,coeff_of_dvd,coeff_of_dvd,map_mul]
  simp

theorem readout_next (hd : 1 ≤ d) (h : X^(d-1) ∣ P) :
    readout d P = coeff ℝ d P + 2 * (d+1 : ℝ) * coeff ℝ (d-1) P := by
  obtain ⟨Q,rfl⟩ := h
  have he (R : Series) : coeff ℝ d (R * X^(d-1)) = coeff ℝ 1 R := by
    simpa only [show 1+(d-1) = d by omega] using coeff_mul_X_pow R (d-1) 1
  rw [readout,mul_comm (X^(d-1)) Q,← mul_assoc,he,he,coeff_of_dvd,coeff_one_mul,
    coeff_plus _ 1 (by omega)]
  simp [Nat.choose_one_right]
  ring

theorem change_variable (M : Gas (V × I)) (B : Gas (V × Unit)) (a : V) (x : I)
    (b : V → ℝ) (hd : n ≤ d) :
    4^(n+1) * (moment (magnetization M a x b) (n+1) - moment (magnetization B a () b) (n+1)) =
      2 * readout n (uniform V (Cover.ratio M B a x b d)) := by
  rw [moment,moment,← sub_div,mul_div_cancel₀ _ (by positivity),← linear_sub]
  have he : magnetization M a x b - magnetization B a () b =
      C ℝ 2 * (X * (down B a () b - down M a x b)) := by
    unfold magnetization
    ring
  rw [he,linear_mul,linear,mul_left_comm,coeff_succ_X_mul,readout]
  congr 1
  rw [← sub_eq_zero,← map_sub,← mul_sub]
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (ratio_congr M B a x b d) _) _ (by omega)

end HighField
end
end NextMoment
