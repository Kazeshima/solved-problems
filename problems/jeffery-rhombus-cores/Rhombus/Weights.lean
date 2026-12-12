import Rhombus.Core
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Weights of the unfilled sectors

Jeffery's first-corona algorithm uses the bounded-composition series
`(1-X)/(1-2X+X^n)`. Only degrees below `2*n` occur. On that interval its
coefficients differ from the unrestricted ones by one explicit correction.
-/

namespace Rhombus.Corona
open PowerSeries Finset
noncomputable section

def compositions (n : ℕ) : ℚ⟦X⟧ :=
  (1-X) * (1 - C ℚ 2 * X + X^n)⁻¹

def ways (n g : ℕ) : ℚ := coeff ℚ g (compositions n)

/-- The first-corona count of A233332, in Jeffery's §2 coefficient model. -/
def total (n k : ℕ) : ℚ :=
  ∑ p ∈ cores n k,
    ways n (p.2.2 + k - p.1.1) * ways n (p.1.1 + (n-k) - p.1.2) *
    ways n (p.1.2 + k - p.2.1) * ways n (p.2.1 + (n-k) - p.2.2)

private theorem gf_mul (n : ℕ) (hn : 2 ≤ n) :
    compositions n - C ℚ 2 * (X * compositions n) + X^n * compositions n = 1-X := by
  have hc : constantCoeff ℚ (1 - C ℚ 2 * X + X^n) ≠ 0 := by
    simp [show n ≠ 0 by omega]
  have h := (PowerSeries.eq_mul_inv_iff_mul_eq
    (φ₁ := compositions n) (φ₂ := 1-X) hc).mp rfl
  rw [← h]
  ring

theorem ways_zero (n : ℕ) (hn : 2 ≤ n) : ways n 0 = 1 := by
  have h := congrArg (coeff ℚ 0) (gf_mul n hn)
  simp only [map_add, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_X_pow_mul',
    if_neg (by omega : ¬ n ≤ 0), mul_zero, sub_zero, add_zero, coeff_one, coeff_X] at h
  simpa [ways] using h

theorem ways_one (n : ℕ) (hn : 2 ≤ n) : ways n 1 = 1 := by
  have h := congrArg (coeff ℚ 1) (gf_mul n hn)
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul',
    if_neg (by omega : ¬ n ≤ 1), add_zero, coeff_one, coeff_X] at h
  have h0 := ways_zero n hn
  unfold ways at *
  rw [coeff_zero_eq_constantCoeff] at h0
  norm_num at h
  linarith

theorem ways_step (n g : ℕ) (hn : 2 ≤ n) :
    ways n (g+2) = 2 * ways n (g+1) - (if n ≤ g+2 then ways n (g+2-n) else 0) := by
  have h := congrArg (coeff ℚ (g+2)) (gf_mul n hn)
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul',
    coeff_one, coeff_X, if_neg (by omega : g+2 ≠ 0),
    if_neg (by omega : g+2 ≠ 1), sub_zero] at h
  unfold ways
  linarith

def w (g : ℕ) : ℚ := if g = 0 then 2 else 1

def correction (n g : ℕ) : ℚ := if n ≤ g then ((g-n : ℕ) : ℚ)+2 else 0

private theorem short (n g : ℕ) (hn : 2 ≤ n) (hg : g < n) :
    2 * ways n g = 2^g * w g := by
  induction g with
  | zero => simp [ways_zero n hn, w]
  | succ g ih =>
    cases g with
    | zero => norm_num [ways_one n hn, w]
    | succ g =>
      specialize ih (by omega)
      rw [ways_step n g hn, if_neg (by omega)]
      simp only [w, Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      rw [pow_succ]
      linarith

/-- A scaled form with no division, including the empty composition. -/
theorem ways_formula (n g : ℕ) (hn : 2 ≤ n) (hg : g < 2*n) :
    2^n * (2 * ways n g) = 2^g * (2^n * w g - correction n g) := by
  induction g with
  | zero => simp [ways_zero n hn, w, correction, show ¬ n ≤ 0 by omega]
  | succ g ih =>
    by_cases h : g+1 < n
    · rw [short n (g+1) hn h]
      simp only [correction, if_neg (by omega : ¬ n ≤ g+1)]
      ring
    cases g with
    | zero => omega
    | succ g =>
      specialize ih (by omega)
      rw [ways_step n g hn, if_pos (by omega)]
      have hs := short n (g+2-n) hn (by omega)
      have hp : (2 : ℚ)^n * 2^(g+2-n) = 2^(g+2) := by
        rw [← pow_add, show n + (g+2-n) = g+2 by omega]
      have ht : (2 : ℚ)^n * (2 * ways n (g+2-n)) = 2^(g+2) * w (g+2-n) := by
        rw [hs, ← mul_assoc, hp]
      have hr : correction n (g+2) = correction n (g+1) + w (g+2-n) := by
        by_cases he : n = g+2
        · subst n
          simp [correction, w]
        · simp only [correction, w, if_pos (by omega : n ≤ g+2),
            if_pos (by omega : n ≤ g+1), if_neg (by omega : g+2-n ≠ 0)]
          rw [show g+2-n = (g+1-n)+1 by omega, Nat.cast_add, Nat.cast_one]
          ring
      rw [hr]
      rw [pow_succ _ (g+1)] at ht ⊢
      simp only [w, Nat.succ_ne_zero, ↓reduceIte] at ih ht ⊢
      linear_combination 2 * ih - ht

end
end Rhombus.Corona
