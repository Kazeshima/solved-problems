import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
The variable of the formal series counts insertions. Its coefficients act on
the free abelian group on ℕ, viewed as univariate integer polynomials.
-/

noncomputable section
namespace SemiBaxter

open Finset

abbrev Poly := ℕ →₀ ℤ
abbrev EndPoly := Module.End ℤ Poly
abbrev Op := PowerSeries EndPoly
abbrev atDeg := PowerSeries.coeff EndPoly

def t : Op := PowerSeries.X
def mon (k : ℕ) : Poly := Finsupp.single k 1
def ofMon (f : ℕ → Poly) : EndPoly := Finsupp.linearCombination ℤ f
def shift : EndPoly := ofMon (fun i => mon (i + 1))
def unitCol : EndPoly := ofMon (fun _ => mon 0)
def X : Op := PowerSeries.C EndPoly shift
def e : Op := PowerSeries.C EndPoly unitCol

theorem comm_t (A : Op) : A * t = t * A :=
  (PowerSeries.commute_X A).eq

theorem t_move (A B : Op) : A * (t * B) = t * (A * B) := by
  rw [← mul_assoc, comm_t, mul_assoc]

@[simp] theorem ofMon_apply (f : ℕ → Poly) (k : ℕ) : ofMon f (mon k) = f k := by
  simp [ofMon, mon]

theorem end_ext {A B : EndPoly} (h : ∀ i, A (mon i) = B (mon i)) : A = B := by
  apply Finsupp.lhom_ext
  intro i b
  have hb : (Finsupp.single i b : Poly) = b • mon i := by
    simp [mon, Finsupp.smul_single]
  rw [hb, map_smul, map_smul, h]

@[simp] theorem shift_mon (k : ℕ) : shift (mon k) = mon (k + 1) := ofMon_apply _ _
@[simp] theorem unitCol_mon (k : ℕ) : unitCol (mon k) = mon 0 := ofMon_apply _ _

@[simp] theorem shift_zero_pow (k : ℕ) : (shift ^ k) (mon 0) = mon k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, shift_mon]

@[simp] theorem eX : e * X = e := by
  unfold e X
  rw [← map_mul]
  congr 1
  apply end_ext
  intro i
  simp [Module.End.mul_apply]

@[simp] theorem ee : e * e = e := by
  unfold e
  rw [← map_mul]
  congr 1
  apply end_ext
  intro i
  simp [Module.End.mul_apply]

@[simp] theorem eXp (k : ℕ) : e * X ^ k = e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, eX]

/-- Supply columns by giving their action on the constant monomial. -/
def columns (f : ℕ → Op) : Op :=
  PowerSeries.mk (fun n => ofMon fun i => atDeg n (f i) (mon 0))

theorem at_columns (f : ℕ → Op) (n i : ℕ) :
    atDeg n (columns f) (mon i) = atDeg n (f i) (mon 0) := by
  unfold columns atDeg
  rw [PowerSeries.coeff_mk, ofMon_apply]

theorem at_col (A : Op) (n k i : ℕ) :
    atDeg n (A * X ^ k * e) (mon i) = atDeg n A (mon k) := by
  unfold X e atDeg
  rw [PowerSeries.coeff_mul_C, ← map_pow, PowerSeries.coeff_mul_C,
    Module.End.mul_apply, Module.End.mul_apply, unitCol_mon, shift_zero_pow]

theorem at_e (A : Op) (n i : ℕ) :
    atDeg n (A * e) (mon i) = atDeg n A (mon 0) := by
  simpa only [pow_zero, mul_one] using at_col A n 0 i

theorem column_eq (f : ℕ → Op) (k : ℕ) :
    columns f * X ^ k * e = f k * e := by
  apply PowerSeries.ext
  intro n
  apply end_ext
  intro i
  rw [at_col, at_e, at_columns]

theorem column_zero (f : ℕ → Op) : columns f * e = f 0 * e := by
  simpa only [pow_zero, mul_one] using column_eq f 0

theorem col_ext {A B : Op} (h : ∀ k, A * X ^ k * e = B * X ^ k * e) :
    A = B := by
  apply PowerSeries.ext
  intro n
  apply end_ext
  intro k
  simpa only [at_col] using congrArg (fun u => atDeg n u (mon 0)) (h k)

theorem cyclic_zero {A B : Op} (h : A * e = 0) (hX : A * X = B * A) :
    A = 0 := by
  apply col_ext
  intro k
  simp only [zero_mul]
  induction k with
  | zero => simpa only [pow_zero, mul_one] using h
  | succ k ih => rw [pow_succ', ← mul_assoc A, hX, mul_assoc B, mul_assoc B, ih, mul_zero]

@[simp] theorem at_zero_t (A : Op) : atDeg 0 (t * A) = 0 := by
  rw [← comm_t]
  exact PowerSeries.coeff_zero_mul_X A

@[simp] theorem at_succ_t (A : Op) (n : ℕ) : atDeg (n + 1) (t * A) = atDeg n A := by
  rw [← comm_t]
  exact PowerSeries.coeff_succ_mul_X n A

end SemiBaxter
