import TraceSchur.Cubic
import TraceSchur.Quartic
import TraceSchur.Quintic
import TraceSchur.Shift
import TraceSchur.Suranyi
import TraceSchur.Higher

/-! # Two trace conjectures for positive matrices

Conjecture 2 is proved for positive semidefinite inputs, with a sharp
translation bound. Conjecture 3 is false; see `Suranyi.counterexample`.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Mat ι}

/-- The stronger semidefinite form of Conjecture 2. -/
theorem schur_nonneg (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) : 0 ≤ tr (schur k A B C) := by
  rcases hk with rfl | rfl | rfl
  · exact schur_one a b c
  · exact schur_two a.1 b.1 c.1
  · exact schur_three a b c

/-- Masoumi's Conjecture 2 for arbitrary positive definite Hermitian inputs. -/
theorem masoumi_conjecture_two (a : A.PosDef) (b : B.PosDef) (c : C.PosDef)
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    0 ≤ (A ^ k * (A - B) * (A - C) + B ^ k * (B - C) * (B - A) +
      C ^ k * (C - A) * (C - B)).trace.re :=
  schur_nonneg a.posSemidef b.posSemidef c.posSemidef k hk

theorem shift_bound {t : ℝ} (ht : 0 ≤ t)
    (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    t ^ k * energy A B C ≤ tr (schur k (shift t A) (shift t B) (shift t C)) := by
  have h₁ := schur_one a b c
  have h₂ := schur_two a.1 b.1 c.1
  have h₃ := schur_three a b c
  rw [← schur_zero a.1 b.1 c.1]
  rcases hk with rfl | rfl | rfl
  · rw [shift_one, pow_one]
    exact le_add_of_nonneg_left h₁
  · rw [shift_two]
    exact le_add_of_nonneg_left (add_nonneg h₂ (mul_nonneg (by positivity) h₁))
  · rw [shift_three]
    exact le_add_of_nonneg_left (add_nonneg
      (add_nonneg h₃ (mul_nonneg (by positivity) h₂)) (mul_nonneg (by positivity) h₁))

/-- Theorem 1 of the note. For sharpness see `equal_pair` and `energy_shift`. -/
theorem schur_sharp {t : ℝ} (ht : 0 ≤ t) (a : (A - t • (1 : Mat ι)).PosSemidef)
    (b : (B - t • (1 : Mat ι)).PosSemidef) (c : (C - t • (1 : Mat ι)).PosSemidef)
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    t ^ k * energy A B C ≤ tr (schur k A B C) := by
  have h := shift_bound ht a b c k hk
  rw [← energy_shift t] at h
  simp only [shift, sub_add_cancel] at h
  exact h

end TraceSchur
