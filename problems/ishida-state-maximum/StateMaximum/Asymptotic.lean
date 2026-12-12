import StateMaximum.Maximum
import StateMaximum.LogCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The power law as an actual equality of real numbers, with the
error in its exponent uniformly bounded for all sufficiently large n.
-/

open Filter Real Asymptotics
noncomputable section

namespace StateMaximum

def logError (n : ℕ) : ℝ :=
  log (log n) / log 2 - (log (pointed n) - log (maximum n)) / log n

theorem error_bound {n : ℕ} (hbig : 24 ≤ Nat.log 2 (Nat.log 2 n)) :
    -20000080016 ≤ logError n ∧ logError n ≤ 269 := by
  have hn : 2 ≤ n := by have := (in_band hbig).n_big; omega
  have hp := pointed_pos n
  have hm := maximum_pos n
  obtain ⟨hl,hu⟩ := maximum_bounds hbig
  obtain ⟨h1,h2⟩ := compare_logs hn
  have h3 := log_cost hn hm hp hl
  have h4 := log_cost hn hp hm (i := 0)
    (j := Nat.log 2 (Nat.log 2 n) + 20000080015) (by rwa [pow_zero,one_mul])
  rw [← neg_sub (log (pointed n)),neg_div] at h4
  push_cast at h3 h4
  unfold logError
  constructor <;> linarith

theorem power_law {n : ℕ} (hn : 2 ≤ n) :
    (maximum n:ℝ) = (pointed n:ℝ) * (n:ℝ) ^ (-log (log n)/log 2 + logError n) := by
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hn' : (0:ℝ) < n := zero_lt_one.trans h
  have hp : (0:ℝ) < pointed n := Nat.cast_pos.mpr (pointed_pos n)
  have hm : (0:ℝ) < maximum n := Nat.cast_pos.mpr (maximum_pos n)
  apply log_injOn_pos hm (mul_pos hp (rpow_pos_of_pos hn' _))
  rw [log_mul hp.ne' (rpow_pos_of_pos hn' _).ne',log_rpow hn',logError,
    neg_div,← add_sub_assoc,neg_add_cancel,zero_sub,neg_mul,
    div_mul_cancel₀ _ (log_pos h).ne']
  ring

/-- Equation (1) with a bounded real error in the exponent. -/
theorem asymptotic :
    ∃ ε : ℕ → ℝ, (ε =O[atTop] (fun _ => (1:ℝ))) ∧
      ∀ᶠ n : ℕ in atTop,
        (maximum n:ℝ) = (pointed n:ℝ) * (n:ℝ) ^ (-log (log n)/log 2 + ε n) := by
  refine ⟨logError,IsBigO.of_bound 20000080016 ?_,?_⟩
  · filter_upwards [eventually_loglog 24] with n hn
    rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
    have he := error_bound hn
    exact ⟨he.1,he.2.trans (by norm_num)⟩
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn using power_law hn

end StateMaximum
