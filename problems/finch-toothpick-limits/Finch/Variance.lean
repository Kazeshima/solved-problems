import Finch.Peak

namespace Finch

noncomputable section

theorem scale_square (k : ℕ) : (k+1)^2 ≤ 3*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2 k]
    by_cases h : k < 2
    · interval_cases k <;> decide
    nlinarith

theorem spread_bound {r s : ℕ} (ht : s ≤ r) (hs : s^2 ≤ r) (hr : 0 < r) :
    spread (r-s) (r/3:ℕ) ≤ 2*r := by
  let t := r/3
  have hl : 3*(t:ℝ) ≤ r := by exact_mod_cast (show 3*t ≤ r by dsimp [t]; omega)
  have hu : (r:ℝ) ≤ 3*t+2 := by exact_mod_cast (show r ≤ 3*t+2 by dsimp [t]; omega)
  have hs' : (s:ℝ)^2 ≤ r := by exact_mod_cast hs
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hd : ((r:ℝ)-3*t)^2 ≤ 4 := by nlinarith
  have he := sq_nonneg ((r:ℝ)-3*t+s)
  unfold spread
  rw [Nat.cast_sub ht]
  change 2*((r:ℝ)-s)/9 + (((r:ℝ)-s)/3-t)^2 ≤ 2*r
  nlinarith

theorem peak_error {s h r : ℕ} (ht : r/3 < 2^s) (hs : s^2 ≤ r) (hr : 0 < r)
    (hh : r ≤ h^2) :
    |(peak r:ℝ)-tail A r (r/3)| ≤ 3*tail A r h := by
  have hh' : 0 < h := by
    by_contra! h'
    simp [show h = 0 by omega] at hh
    omega
  have hs' : s ≤ r := by nlinarith
  have he := peak_estimate hs' ht hh'
  have hu : ∀ i : ℕ, i ≤ s → spread (r-i) (r/3:ℕ) / (h:ℝ)^2 ≤ 2 := by
    intro i hi
    rw [div_le_iff₀ (by positivity)]
    refine (spread_bound (hi.trans hs') ((Nat.pow_le_pow_left hi 2).trans hs) hr).trans ?_
    have ht' : (r:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast hh
    linarith
  have hl := hu s le_rfl
  have hh₀ := hu 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hh₀
  have hp : (0:ℝ) ≤ tail A r h := by positivity
  rw [abs_le]
  constructor
  · linarith [he.1,mul_le_mul_of_nonneg_left hl hp]
  · linarith [he.2,mul_le_mul_of_nonneg_left hh₀ hp]

end
end Finch
