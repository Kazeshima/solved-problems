import StateMaximum.Tilt

/-!
Elementary estimates for the first two coupon moments. They apply
to the integer horizons without any asymptotic interchange of sums.
-/

open Real
noncomputable section

namespace StateMaximum.RandomBlock

theorem coupon_power {x c : ℝ} (hc : 0 ≤ c) (hx : c < x ∨ c = x ∧ 0 < c) (t : ℕ) :
    (x-c)^t ≤ x^t * exp (-(c*t)/x) := by
  have hp : 0 < x := by rcases hx with h | h <;> linarith
  have he : x-c ≤ x * exp (-c/x) := by
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (-c/x)) hp.le
    have hf : x * (-c/x) = -c := mul_div_cancel₀ _ hp.ne'
    linarith
  have hn : 0 ≤ x-c := by rcases hx with h | h <;> linarith
  have hm := pow_le_pow_left₀ hn he t
  rw [mul_pow,← exp_nat_mul,show (t:ℝ)*(-c/x) = -(c*t)/x by ring] at hm
  exact hm

theorem coupon_inverse {x : ℝ} (hx : 1 < x) (t : ℕ) :
    x^t * exp (-(t:ℝ)/(x-1)) ≤ (x-1)^t := by
  have hp : 0 < x-1 := by linarith
  have hv : x ≤ (x-1)*exp (1/(x-1)) := by
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(x-1))) hp.le
    have hf : (x-1)*(1/(x-1)) = 1 := mul_div_cancel₀ _ hp.ne'
    linarith
  have he := pow_le_pow_left₀ (show 0 ≤ x by linarith) hv t
  rw [mul_pow,← exp_nat_mul,show (t:ℝ)*(1/(x-1)) = t/(x-1) by ring] at he
  refine (mul_le_mul_of_nonneg_right he (exp_nonneg _)).trans ?_
  rw [mul_assoc,← exp_add,show (t:ℝ)/(x-1) + -(t:ℝ)/(x-1) = 0 by ring,exp_zero,mul_one]

theorem coupon_early_algebra {h b m : ℝ} {t : ℕ}
    (hh : 2 ≤ h) (hb : 1 < b) (ht : (t:ℝ) = h*(m-8))
    (hm : t/(b-1) ≤ m - 8 + 1/100)
    (hz : 64 ≤ h * exp (8-m)) :
    7 * ((b^t)^2 * ((h-1)^t*h + (h-2)^t*(h*(h-1)))) ≤
      8 * (h^t * ((b-1)^t*h)^2) := by
  have hp : 0 < h := by linarith
  let Z := h * exp (8-m)
  have he (c : ℝ) : -(c*t)/h = c*(8-m) := by
    rw [ht,div_eq_iff hp.ne']
    ring
  have h1 := coupon_power (x := h) (c := 1) (by norm_num) (.inl (by linarith)) t
  have h2 := coupon_power (x := h) (c := 2) (by norm_num)
    (by rcases hh.lt_or_eq with h | h; exact .inl h; exact .inr ⟨h,by norm_num⟩) t
  rw [he,one_mul] at h1
  rw [he,show (2:ℝ)*(8-m) = (8-m)+(8-m) by ring,exp_add] at h2
  have upper : (h-1)^t*h + (h-2)^t*(h*(h-1)) ≤ h^t * (Z + Z^2) := by
    have ha := mul_le_mul_of_nonneg_right h1 hp.le
    have hc : h * (h-1) ≤ h*h := mul_le_mul_of_nonneg_left (by linarith) hp.le
    have hd := mul_le_mul h2 hc (mul_nonneg hp.le (by linarith)) (by positivity)
    unfold Z
    linarith only [ha,hd]
  have low : (99/100) * b^t * Z ≤ (b-1)^t * h := by
    have hl : 99/100 ≤ exp (-(1/100:ℝ)) := by linarith [add_one_le_exp (-(1/100:ℝ))]
    have hs : (99/100) * exp (8-m) ≤ exp (-(t:ℝ)/(b-1)) := by
      refine (mul_le_mul_of_nonneg_right hl (exp_nonneg _)).trans ?_
      rw [← exp_add,exp_le_exp,neg_div]
      linarith
    have hu := (mul_le_mul_of_nonneg_left hs (pow_nonneg (by linarith : 0 ≤ b) t)).trans
      (coupon_inverse hb t)
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right hu hp.le]
  have hZ : 64 ≤ Z := hz
  have hf : 7*(Z + Z^2) ≤ 8*((99/100)*Z)^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left hf (show 0 ≤ h^t * (b^t)^2 by positivity)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
    have : 0 ≤ Z := by linarith
    have : 0 ≤ b := by linarith
    positivity) low 2) (pow_nonneg hp.le t)
  linarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg (b^t)),hu,hv]

end StateMaximum.RandomBlock
