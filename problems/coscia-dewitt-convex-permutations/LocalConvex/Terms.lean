import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locally uniform bounds for the series solving the tail recurrence. -/
namespace LocalConvex
noncomputable section
open Filter Topology

/-- Rational summands of the normalized tail. The last index is the series index. -/
def term (k : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | i, n+1 => -z^(i+k+2) * term k z (i+k+1) n / (1 - z^(n+1))

variable {k i j n : ℕ} {z : ℂ} {r : ℝ}

theorem shift_term (k : ℕ) (z : ℂ) (i j n : ℕ) :
    term k z (i+j) n = z^(j*n) * term k z i n := by
  induction n generalizing i with
  | zero => simp [term]
  | succ n ih =>
    rw [term,term,show i+j+k+2 = i+k+2+j by omega, pow_add,
        show i+j+k+1 = i+k+1+j by omega,ih,Nat.mul_succ,pow_add]
    ring

theorem lower_den (hz : ‖z‖ ≤ r) (hr : r < 1) (n : ℕ) :
    1 - r ≤ ‖1 - z^(n+1)‖ := by
  refine le_trans ?_ (norm_sub_norm_le (1 : ℂ) _)
  rw [norm_one,norm_pow]
  exact sub_le_sub_left (le_trans
    (by simpa using pow_le_pow_of_le_one (norm_nonneg z) (hz.trans hr.le) (Nat.succ_pos n : 1 ≤ n+1)) hz) _

theorem ne_den (hz : ‖z‖ < 1) (n : ℕ) : 1 - z^(n+1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (lower_den le_rfl hz n))

def major (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (r^n / (1-r)) * major r n

theorem major_nonneg (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) : 0 ≤ major r n := by
  induction n with
  | zero => simp [major]
  | succ n ih => exact mul_nonneg (div_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hr'.le)) ih

theorem major_sum (hr : 0 ≤ r) (hr' : r < 1) : Summable (major r) := by
  refine summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < (1-r)/2 by linarith))] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (major_nonneg hr hr' _),
      abs_of_nonneg (major_nonneg hr hr' _),major]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1-r)).mpr
    (by linarith)) (major_nonneg hr hr' _)

theorem term_bound (hz : ‖z‖ ≤ r) (hr : r < 1) (k i n : ℕ) :
    ‖term k z i n‖ ≤ major r n := by
  have hr0 := (norm_nonneg z).trans hz
  induction n with
  | zero => simp [term,major]
  | succ n ih =>
    rw [term, Nat.add_assoc i k 1, shift_term, norm_div,norm_mul,norm_neg,
        norm_mul,norm_pow,norm_pow,major,div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg (pow_nonneg hr0 _) (major_nonneg hr0 hr _)) ?_
      (sub_pos.mpr hr) (lower_den hz hr n)
    have hpow : ‖z‖^((k+1)*n) ≤ r^n := by
      exact (pow_le_pow_of_le_one (norm_nonneg _) (hz.trans hr.le)
        (show n ≤ (k+1)*n by rw [Nat.add_mul,one_mul]; omega)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hz _)
    have hh := mul_le_mul hpow ih (norm_nonneg _) (pow_nonneg hr0 _)
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) (hz.trans hr.le))).trans hh

theorem term_sum (hz : ‖z‖ < 1) (k i : ℕ) : Summable (term k z i) :=
  (major_sum (norm_nonneg _) hz).of_norm_bounded _ (term_bound le_rfl hz k i)

end
end LocalConvex
