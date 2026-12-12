import NextMoment.Residue

/-! Characterization and uniqueness of the normalized high-field moments. -/

namespace NextMoment
noncomputable section
namespace HighField
open PowerSeries Finset
variable {P Q : Series} {n i d : ℕ}

def moment (P : Series) (n : ℕ) := linear n P / 4^n

def expansion (q : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ range (d+1), C ℝ (q i) * (fieldVar^i * spin)

def Represents (P : Series) (q : ℕ → ℝ) :=
  ∀ d, X^(d+1) ∣ P - expansion q d

theorem linear_sub (n : ℕ) (P Q : Series) : linear n (P-Q) = linear n P - linear n Q := by
  rw [linear,mul_sub,map_sub,linear,linear]

theorem linear_mul (n : ℕ) (b : ℝ) (P : Series) : linear n (C ℝ b * P) = b * linear n P := by
  rw [linear,mul_left_comm,coeff_C_mul,linear]

theorem linear_expansion (q : ℕ → ℝ) (hn : n ≤ d) :
    linear n (expansion q d) = q n * 4^n := by
  unfold linear expansion
  rw [mul_sum,map_sum,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [mul_left_comm,coeff_C_mul,← linear,linear_basis,if_pos rfl]
  · intro j _ hj
    rw [mul_left_comm,coeff_C_mul,← linear,linear_basis,if_neg hj,mul_zero]

theorem coeff_of_dvd (P : Series) (n : ℕ) :
    coeff ℝ n (P * X^n) = constantCoeff ℝ P := by
  simpa only [zero_add,coeff_zero_eq_constantCoeff] using coeff_mul_X_pow P n 0

theorem first_linear (h : X^n ∣ P) : linear n P = coeff ℝ n P := by
  obtain ⟨Q,rfl⟩ := h
  rw [linear,mul_comm (X^n) Q,← mul_assoc,coeff_of_dvd,coeff_of_dvd,map_mul]
  simp

theorem linear_congr (hn : n ≤ d) (h : X^(d+1) ∣ P - Q) : linear n P = linear n Q := by
  have hh : X^(d+1) ∣ plus^(2*n) * (P-Q) := dvd_mul_of_dvd_right h _
  have he : linear n (P-Q) = 0 := X_pow_dvd_iff.mp hh n (by omega)
  rwa [linear_sub,sub_eq_zero] at he

theorem represents (P : Series) : Represents P (moment P) := by
  intro d
  rw [X_pow_dvd_iff]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← first_linear (X_pow_dvd_iff.mpr (fun k hk => ih k hk (by omega))),
      linear_sub,linear_expansion _ (by omega),moment,div_mul_cancel₀ _ (by positivity),sub_self]

theorem Represents.unique {q : ℕ → ℝ} (h : Represents P q) : q = moment P := by
  funext n
  have he := linear_congr (le_refl n) (h n)
  rw [linear_expansion _ le_rfl] at he
  rw [moment,he,mul_div_cancel_right₀ _ (by positivity)]

end HighField
end
end NextMoment
