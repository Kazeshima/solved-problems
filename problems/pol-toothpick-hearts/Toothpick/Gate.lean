import Toothpick.Front

/-!
The extra east input along the folded diagonal. It first fires when
the next diagonal site has been reached in the preceding generation.
At zero, the initial quarter-circle supplies this input directly.
-/

namespace Toothpick

def Gate (n : ℕ) (i : ℤ) := i = 0 ∨ 2*i+4 ≤ n ∧ -2*i ≤ n

theorem gate_negative (n : ℕ) {i : ℤ} (hi : i < 0) : Gate n i ↔ T n (i+1) i := by
  rw [Gate, diag_right n hi]
  omega

theorem gate_step (n : ℕ) (i : ℤ) :
    Gate (n+1) i ↔ Gate n i ∨ One (i = 0) (T n (i+1) (i+1)) := by
  unfold Gate One
  rw [diag]
  omega

theorem gate_passage (n : ℕ) (i : ℤ) :
    T (n+1) i i ↔ T n i i ∨ One (T n (i-1) i) (Gate n i) := by
  rw [diag, diag]
  by_cases hp : 0 < i
  · rw [diag_left n hp, Gate, One]
    omega
  · by_cases hl : T n (i-1) i
    · have h := speed hl
      rw [Within, if_neg (by omega)] at h
      exact iff_of_true (by omega) (Or.inl (by omega))
    · simp only [One, Gate, hl, not_false_eq_true, and_true, false_and, false_or]
      omega

/-- East input to a column block, modified only on the boundary. -/
def eastInput (n : ℕ) (x y : ℤ) := if x = y then Gate n y else T n (x+1) y

theorem off_east (n : ℕ) {x y : ℤ} (hlt : x < y) :
    eastInput n x y ↔ T n (x+1) y := by rw [eastInput, if_neg (by omega)]

@[simp] theorem diag_east (n : ℕ) (i : ℤ) : eastInput n i i ↔ Gate n i := by
  simp [eastInput]

theorem column_passage (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    T (n+1) x y ↔ T n x y ∨ One (T n (x-1) y) (eastInput n x y) := by
  by_cases h : x = y
  · subst x
    rw [diag_east, gate_passage]
  · rw [eastInput, if_neg h, t_vertical n he, or_iff_right (by omega : ¬(x = 0 ∧ y = 0))]

end Toothpick
