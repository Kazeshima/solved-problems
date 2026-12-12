import StateMaximum.Pointed
import StateMaximum.Window

/-!
Comparison with a shifted term of the pointed-partition sum. The
neighboring term at a maximum pays for each unit in the lower-bound
loss. No saddle-point approximation is needed.
-/

open Real
noncomputable section

namespace StateMaximum

theorem power_change {a c t d : ℕ} (ha : 0 < a) (hc : t*c ≤ d*a) :
    (a+c)^t ≤ 4^d*a^t := by
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have he : (a:ℝ)+c ≤ exp ((c:ℝ)/a) * a := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp ((c:ℝ)/a)) hp.le
    linarith [div_mul_cancel₀ (c:ℝ) hp.ne']
  have hs : (t:ℝ) * ((c:ℝ)/a) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    exact_mod_cast hc
  have hm := pow_le_pow_left₀ (by positivity) he t
  rw [mul_pow,← exp_nat_mul] at hm
  have hv := (exp_le_exp_of_le hs).trans ((RandomBlock.exp_le_three d).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) _))
  have hu := hm.trans (mul_le_mul_of_nonneg_right hv (pow_nonneg hp.le t))
  exact_mod_cast hu

theorem point_shift {n a k M : ℕ} (ha : 0 < a) (hk : a+k ≤ n) (hm : n ≤ M*a) :
    n^k * (n.choose (a+k) * a^(n-(a+k))) ≤ M^(2*k) * point n a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ha (n := k))
  calc
    _ = n^k * ((a^k * n.choose (a+k)) * a^(n-(a+k))) := by ring
    _ ≤ n^k * ((n^k * n.choose a) * a^(n-(a+k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (choose_down _ _ _))
    _ = n^(2*k) * (n.choose a * a^(n-(a+k))) := by rw [show 2*k = k+k by omega,pow_add]; ring
    _ ≤ (M*a)^(2*k) * (n.choose a * a^(n-(a+k))) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
    _ = _ := by
      rw [mul_pow,point,show n-a = k+(n-(a+k)) by omega,pow_add,
        show 2*k = k+k by omega,pow_add,pow_add]
      ring

theorem peak_ratio {n h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) (hl : h ≤ n)
    (hi : ∀ i ≤ n, point n i ≤ point n h) :
    (h+1)^(n-h) ≤ (2*n)*h^(n-h) := by
  by_cases ht : n-h ≤ h
  · have hu := power_change (a := h) (c := 1) (t := n-h) (d := 1) hh (by omega)
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))
  have he : h+1 ≤ n := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.choose_pos hl)
    (show 0 < n-h by omega))
  calc
    _ = (h+1)^2 * point n (h+1) := by
      rw [← Nat.choose_succ_right_eq,point,show n-h = n-(h+1)+1 by omega,pow_succ]
      ring
    _ ≤ n^2 * point n h := Nat.mul_le_mul (Nat.pow_le_pow_left he _) (hi _ he)
    _ ≤ (2*n*(n-h)) * point n h := Nat.mul_le_mul_right _
      (by nlinarith [show n ≤ 2*(n-h) by omega])
    _ = _ := by rw [point]; ring

theorem transfer_ratio {n h b : ℕ} (hb : 0 < b) (hbh : b ≤ h)
    (ht : (n-h)*(h-b) ≤ b*(h+1))
    (hr : (h+1)^(n-h) ≤ (2*n)*h^(n-h)) :
    (b+1)^(n-h) ≤ 8*n * b^(n-h) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hb.trans_le hbh) (n := n-h))
  calc
    _ = (b*(h+1)+(h-b))^(n-h) := by
      rw [← mul_pow,show (b+1)*h = b*(h+1)+(h-b) by
        rw [mul_add,mul_one,add_assoc,Nat.add_sub_of_le hbh,add_mul,one_mul]]
    _ ≤ 4^1 * (b*(h+1))^(n-h) := power_change (by positivity) (by simpa using ht)
    _ = 4^1 * b^(n-h) * (h+1)^(n-h) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

end StateMaximum
