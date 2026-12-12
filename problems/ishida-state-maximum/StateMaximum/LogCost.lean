import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
Comparison between iterated binary logarithms with floors and the
real-valued correction log(log n)/log 2 used in the paper.
-/

open Real
noncomputable section

namespace StateMaximum

private theorem binary_interval {n : ℕ} (hn : 0 < n) :
    2^(Nat.log 2 n) ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2^(Nat.log 2 n + 1) := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  · exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

theorem compare_logs {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (Nat.log 2 n) : ℝ)-1 ≤ log (log n) / log 2 ∧
    log (log n) / log 2 ≤ (Nat.log 2 (Nat.log 2 n) : ℝ)+1 := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn : 2^1 ≤ n)
  have hlo : (1:ℝ)/2 ≤ log 2 := by
    have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hu
    linarith
  have hhi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : (0:ℝ) < log 2 := by linarith
  have hln : (0:ℝ) < log n := log_pos (by exact_mod_cast (show 1 < n from hn))
  have hl := log_le_log (by positivity) (binary_interval (by omega : 0 < n)).1
  have hh := log_le_log (by positivity) (binary_interval (by omega : 0 < n)).2
  rw [log_pow] at hl hh
  have hu : (2:ℝ)^k ≤ 2 * log n := by
    refine (binary_interval hm).1.trans ?_
    have he := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) m)
    unfold m at *
    linarith
  have hv : log n ≤ (2:ℝ)^(k+1) := by
    have he := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) (m+1))
    have ht : m+1 ≤ 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    refine le_trans (hh.trans (he.trans (le_of_eq (mul_one _)))) ?_
    exact_mod_cast ht
  have h1 := log_le_log (by positivity) hu
  have h2 := log_le_log hln hv
  rw [log_pow,log_mul (by norm_num) hln.ne'] at h1
  rw [log_pow,Nat.cast_succ] at h2
  change (k:ℝ)-1 ≤ _ ∧ _ ≤ (k:ℝ)+1
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr h2⟩

theorem log_cost {n f g i j : ℕ} (hn : 2 ≤ n) (hf : 0 < f) (hg : 0 < g)
    (h : n^i*f ≤ n^j*g) :
    (i:ℝ) - j ≤ (log g - log f) / log n := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have he : (n:ℝ)^i*f ≤ (n:ℝ)^j*g := by exact_mod_cast h
  have hu := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hu
  exact (le_div_iff₀ (log_pos hp)).mpr (by linarith)

end StateMaximum
