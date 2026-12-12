import Rhombus.Recurrence
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases

/-!
# The conjectured generating functions for A233331 and A233329

All power series are formal over the rationals. A column is indexed by the
actual row number n, including the zeros below its starting row 2k.
-/

namespace Rhombus
open PowerSeries
noncomputable section

def column (k : ℕ) : ℚ⟦X⟧ := mk fun n => count n k

def denominator : ℚ⟦X⟧ := (1+X)^2 * (1-X)^5

private theorem unit_denominator : constantCoeff ℚ denominator ≠ 0 := by
  simp [denominator]

private def term (k n d : ℕ) : ℚ :=
  if d ≤ n then count (n-d) k else 0

private theorem coeff_product (k n : ℕ) :
    coeff ℚ n (column k * denominator) =
      (count n k : ℚ) - 3*term k n 1 + term k n 2 + 5*term k n 3 -
      5*term k n 4 - term k n 5 + 3*term k n 6 - term k n 7 := by
  have he (f : ℚ⟦X⟧) :
      f * denominator = f - C ℚ 3 * (X^1*f) + X^2*f + C ℚ 5 * (X^3*f) -
        C ℚ 5 * (X^4*f) - X^5*f + C ℚ 3 * (X^6*f) - X^7*f := by
    norm_num [denominator, map_ofNat]
    ring
  rw [he]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', column, coeff_mk, term]

theorem coeff_vanish (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k+8 ≤ n) :
    coeff ℚ n (column k * denominator) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+7 := ⟨n-7, by omega⟩
  rw [coeff_product]
  have h (d : ℕ) (hd : d ≤ 7) :
      term k (m+7) d = count (m+(7-d)) k := by
    simp only [term, if_pos (by omega : d ≤ m+7), show m+7-d = m+(7-d) by omega]
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  exact recurrence m k hk (by omega)

/-- A233331's common denominator and an explicit upper bound on the numerator degree. -/
theorem all_columns (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Polynomial ℚ, G.natDegree ≤ 2*k+7 ∧
      column k = (G : ℚ⟦X⟧) * denominator⁻¹ := by
  refine ⟨trunc (2*k+8) (column k * denominator), ?_, ?_⟩
  · exact Nat.le_of_lt_succ (natDegree_trunc_lt _ (2*k+7))
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq unit_denominator]
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · rfl
    · exact coeff_vanish k n hk (by omega)

private theorem known_terms (n : ℕ) (hn : n < 10) :
    (count n 1 : ℚ) =
      if n = 0 then 0 else if n = 1 then 0 else if n = 2 then 1 else if n = 3 then 7
      else if n = 4 then 21 else if n = 5 then 51 else if n = 6 then 102
      else if n = 7 then 186 else if n = 8 then 310 else 490 := by
  rw [count_formula _ 1 le_rfl]
  interval_cases n <;> norm_num [value, poly, labelled, tri]

/-- The first column, indexed by row. -/
theorem first_column :
    column 1 = (X^2 * (1+4*X+X^2)) * denominator⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq unit_denominator]
  have he : (X^2 * (1+4*X+X^2) : ℚ⟦X⟧) = X^2 + C ℚ 4 * X^3 + X^4 := by
    norm_num [map_ofNat]
    ring
  rw [he]
  ext n
  simp only [map_add, coeff_C_mul, coeff_X_pow]
  by_cases hn : n < 10
  · rw [coeff_product]
    have h (d : ℕ) : (count (n-d) 1 : ℚ) = _ := known_terms (n-d) (by omega)
    rw [known_terms n hn]
    simp only [term, h]
    interval_cases n <;> norm_num
  · rw [coeff_vanish 1 n le_rfl (by omega)]
    simp [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]

/-- The source series for A233329 starts at degree zero. -/
def a233329 : ℚ⟦X⟧ := (1+4*X+X^2) * denominator⁻¹

/-- Entry n of A233329 is entry n+2 in the first column of A233331. -/
theorem first_column_shift (n : ℕ) :
    (count (n+2) 1 : ℚ) = coeff ℚ n a233329 := by
  have h : coeff ℚ (n+2) (column 1) = count (n+2) 1 := coeff_mk _ _
  rw [← h, first_column, mul_assoc]
  exact coeff_X_pow_mul a233329 2 n

end
end Rhombus
