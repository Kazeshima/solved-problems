import ConvexLarge.Upper
import ConvexLarge.Factorial
import ConvexPatterns.Limit

/-! For fixed bin size, remove the polynomial loss in n. -/
namespace ConvexLarge
open Filter Topology ConvexPatterns
noncomputable section

def upper (k : ℕ) := limsup (rootCount k) atTop
def binRoot (m : ℕ) := (m.factorial:ℝ)^((m:ℝ)⁻¹)

variable {m n k : ℕ}

theorem one_le_binRoot (m : ℕ) : 1 ≤ binRoot m :=
  Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos m) (by positivity)

theorem upper_power (k : ℕ) (hm : 0 < m) (hn : 2 ≤ n) :
    (LocalConvex.count k n : ℝ) ≤
      (n:ℝ)^2 * (m.factorial:ℝ) * (ceilingRate (k/m+4)*binRoot m)^n := by
  let r := k/m+4
  have hr : 1 ≤ r := Nat.succ_pos _
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h : (LocalConvex.count k n : ℝ) * (((r:ℝ)^r)^n) ≤
      (n:ℝ)^2 * (((r:ℝ)+1)^(r+1))^n * ((m.factorial:ℝ)^(n/m)*m.factorial) := by
    exact_mod_cast (show LocalConvex.count k n * (r^r)^n ≤
      n^2 * ((r+1)^(r+1))^n * (m.factorial^(n/m)*m.factorial) from weighted_upper k hm hn)
  have he : binRoot m ^ m = m.factorial := Real.rpow_inv_natCast_pow (fact_pos m).le hm.ne'
  have hu : (m.factorial:ℝ)^(n/m) ≤ binRoot m ^ n := by
    rw [← he,← pow_mul]
    exact pow_le_pow_right₀ (one_le_binRoot _) (Nat.mul_div_le _ _)
  have hh : (LocalConvex.count k n : ℝ) ≤
      (n:ℝ)^2 * (ceilingRate r)^n * ((m.factorial:ℝ)^(n/m)*m.factorial) := by
    rw [ceilingRate,div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr h
  apply hh.trans
  rw [mul_pow,mul_mul_mul_comm ((n:ℝ)^2) (m.factorial:ℝ),mul_comm (m.factorial:ℝ)]
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (fact_pos _).le)
  exact mul_nonneg (by positivity) (pow_nonneg (ceiling_pos hr).le _)

theorem upper_rate (hk : 0 < k) (hm : 0 < m) :
    upper k ≤ ceilingRate (k/m+4)*binRoot m := by
  let R := ceilingRate (k/m+4)*binRoot m
  have hp : 0 < R := mul_pos (ceiling_pos (Nat.succ_pos _))
    (lt_of_lt_of_le zero_lt_one (one_le_binRoot _))
  apply (limsup_le_iff' (root_lower_bdd k).isCoboundedUnder_le (root_upper_bdd hk)).mpr
  intro t ht
  have ht' : 0 < t := hp.trans ht
  have hf := fact_pos m
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_div hp).mpr ht)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / m.factorial by positivity))
  filter_upwards [hh,eventually_ge_atTop (2:ℕ)] with n hn hn'
  change (n:ℝ)^2 / (t/R)^n < 1 / m.factorial at hn
  rw [div_lt_div_iff₀ (by positivity) hf,one_mul,div_pow,lt_div_iff₀ (by positivity)] at hn
  have hu := (upper_power k hm hn').trans hn.le
  exact le_trans (Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ (n:ℝ)⁻¹))
    (Real.pow_rpow_inv_natCast ht'.le (by omega : n ≠ 0)).le

end
end ConvexLarge
