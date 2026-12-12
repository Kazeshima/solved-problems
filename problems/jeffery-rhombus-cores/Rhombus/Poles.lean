import Rhombus.Series

/-!
# The two poles of every core column are genuine

Evaluating the numerator at 1 and −1 is equivalent to taking one sufficiently
late coefficient after dropping the corresponding factor of the denominator.
These evaluations are 6 and ±2, independent of the square exception.
-/

namespace Rhombus
open PowerSeries
noncomputable section

private def plus : ℚ⟦X⟧ := (1+X)^2 * (1-X)^4
private def minus : ℚ⟦X⟧ := (1+X) * (1-X)^5

private theorem telescoping (f : ℚ⟦X⟧) (s : ℚ) (hs : s*s = 1) (n : ℕ) :
    (trunc (n+1) (f - C ℚ s * (X*f))).eval s = coeff ℚ n f * s^n := by
  induction n with
  | zero =>
    simp [trunc_one_left,coeff_zero_eq_constantCoeff]
  | succ n ih =>
    rw [trunc_succ _ (n+1),Polynomial.eval_add,ih,Polynomial.eval_monomial,map_sub,
        coeff_C_mul,coeff_succ_X_mul,pow_succ]
    linear_combination -(coeff ℚ n f * s^n) * hs

private def row (k n d : ℕ) : ℚ := if d ≤ n then count (n-d) k else 0

private theorem plus_coeff (k n : ℕ) :
    coeff ℚ n (column k * plus) = (count n k : ℚ) - 2*row k n 1 - row k n 2 +
      4*row k n 3 - row k n 4 - 2*row k n 5 + row k n 6 := by
  have he (f : ℚ⟦X⟧) :
      f * plus = f - C ℚ 2 * (X^1*f) - X^2*f + C ℚ 4 * (X^3*f) - X^4*f -
        C ℚ 2 * (X^5*f) + X^6*f := by
    norm_num [plus,map_ofNat]
    ring
  rw [he]
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',column,coeff_mk,row]

private theorem minus_coeff (k n : ℕ) :
    coeff ℚ n (column k * minus) = (count n k : ℚ) - 4*row k n 1 + 5*row k n 2 -
      5*row k n 4 + 4*row k n 5 - row k n 6 := by
  have he (f : ℚ⟦X⟧) :
      f * minus = f - C ℚ 4 * (X^1*f) + C ℚ 5 * (X^2*f) - C ℚ 5 * (X^4*f) +
        C ℚ 4 * (X^5*f) - X^6*f := by
    norm_num [minus,map_ofNat]
    ring
  rw [he]
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',column,coeff_mk,row]

set_option maxHeartbeats 1800000 in
private theorem final_coeff (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    coeff ℚ (n+6) (column k * plus) = 6 ∧
    coeff ℚ (n+6) (column k * minus) =
      2 + 4*((((n+k)/2 : ℕ) : ℚ) - (((n+1+k)/2 : ℕ) : ℚ)) := by
  have h (d : ℕ) (hd : d ≤ 6) : row k (n+6) d = value (n+(6-d)) k := by
    rw [row, if_pos (by omega), after_square _ k hk (by omega),
        show n+6-d = n+(6-d) by omega]
  rw [plus_coeff,minus_coeff,after_square _ k hk (by omega),
      h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
      h 5 (by decide),h 6 (by decide)]
  norm_num only [show 6-1=5 by decide,show 6-2=4 by decide,show 6-3=3 by decide,
    show 6-4=2 by decide,show 6-5=1 by decide,show 6-6=0 by decide,Nat.add_zero]
  unfold value
  rw [show (n+6+k)/2 = (n+k)/2 + 3 by omega,
      show (n+5+k)/2 = (n+1+k)/2 + 2 by omega,
      show (n+4+k)/2 = (n+k)/2 + 2 by omega,
      show (n+3+k)/2 = (n+1+k)/2 + 1 by omega,
      show (n+2+k)/2 = (n+k)/2 + 1 by omega,
      show (2*(n+6)-k)/2 = (2*n-k)/2 + 6 by omega,
      show (2*(n+5)-k)/2 = (2*n-k)/2 + 5 by omega,
      show (2*(n+4)-k)/2 = (2*n-k)/2 + 4 by omega,
      show (2*(n+3)-k)/2 = (2*n-k)/2 + 3 by omega,
      show (2*(n+2)-k)/2 = (2*n-k)/2 + 2 by omega,
      show (2*(n+1)-k)/2 = (2*n-k)/2 + 1 by omega]
  push_cast
  unfold poly labelled tri
  constructor <;> ring

/-- Neither factor of the conjectured denominator cancels in any column. -/
theorem reduced_columns (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Polynomial ℚ, G.natDegree ≤ 2*k+7 ∧
      column k = (G : ℚ⟦X⟧) * denominator⁻¹ ∧
      G.eval 1 = 6 ∧ G.eval (-1) = if k%2 = 0 then 2 else -2 := by
  obtain ⟨G,hd,he⟩ := all_columns k hk
  refine ⟨G,hd,he,?_⟩
  have hc : column k * denominator = (G : ℚ⟦X⟧) :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [denominator])).mp he
  let n := 2*k+2
  have ht : trunc (n+6+1) (column k * denominator) = G := by
    rw [hc,trunc_coe_eq_self (by unfold n;omega : G.natDegree < n+6+1)]
  have hp : column k * denominator = column k * plus - C ℚ 1 * (X*(column k * plus)) := by
    simp only [denominator,plus,map_one]
    ring
  have hm : column k * denominator = column k * minus - C ℚ (-1) * (X*(column k * minus)) := by
    simp only [denominator,minus,map_neg,map_one]
    ring
  obtain ⟨h₁,h₂⟩ := final_coeff n k hk (by unfold n;omega)
  rw [← ht]
  constructor
  · rw [hp,telescoping _ _ (by norm_num),h₁,one_pow,mul_one]
  · have hs : (-1:ℚ)^(n+6) = 1 := by
      rw [show n+6=2*(k+4) by unfold n;omega,pow_mul]
      norm_num
    rw [hm,telescoping _ _ (by norm_num),h₂,hs,mul_one]
    split
    · rw [show (n+1+k)/2 = (n+k)/2 by unfold n;omega]
      ring
    · rw [show (n+1+k)/2 = (n+k)/2+1 by unfold n;omega]
      push_cast
      ring

end
end Rhombus
