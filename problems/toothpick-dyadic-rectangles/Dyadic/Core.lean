import Toothpick.Front
import Toothpick.Straight

/-!
Ordinary length-two toothpicks. Integer time makes the translations
in the dyadic recursion uniform. We only advance at nonnegative times.
-/

namespace Sieve

open Toothpick

def C (n x y : ℤ) := T n.toNat x y

theorem original (n : ℕ) (x y : ℤ) :
    C n x y ↔ (ordinary n x y).vertical ∨ (ordinary n x y).horizontal := by
  rw [C, Int.toNat_natCast, ordinary_eq]
  simp only [encoded]
  by_cases he : (x+y)%2 = 0
  · simp [he]
  · simp [show (x+y)%2 = 1 by omega]

variable {n x y : ℤ}

theorem vertical (hn : 0 ≤ n) (he : (x+y)%2 = 0) :
    C (n+1) x y ↔ C n x y ∨ x = 0 ∧ y = 0 ∨ Toothpick.One (C n (x-1) y) (C n (x+1) y) := by
  unfold C
  rw [show (n+1).toNat = n.toNat+1 by omega, t_vertical _ he]

theorem horizontal (hn : 0 ≤ n) (ho : (x+y)%2 = 1) :
    C (n+1) x y ↔ C n x y ∨ Toothpick.One (C n x (y-1)) (C n x (y+1)) := by
  unfold C
  rw [show (n+1).toNat = n.toNat+1 by omega, t_horizontal _ ho]

theorem bounds_v (he : (x+y)%2 = 0) (ht : C n x y) :
    2*x+1 ≤ n ∧ 1-2*x ≤ n ∧ 2*y+1 ≤ n ∧ 1-2*y ≤ n := by
  have h := speed ht
  rw [Within, if_pos he] at h
  omega

theorem bounds_h (ho : (x+y)%2 = 1) (ht : C n x y) :
    2*x+2 ≤ n ∧ 2-2*x ≤ n ∧ 2*y ≤ n ∧ -2*y ≤ n := by
  have h := speed ht
  rw [Within, if_neg (by omega)] at h
  omega

theorem bounds (ht : C n x y) :
    2*x+1 ≤ n ∧ 1-2*x ≤ n ∧ 2*y ≤ n ∧ -2*y ≤ n := by
  by_cases he : (x+y)%2 = 0
  · have := bounds_v he ht
    omega
  · have := bounds_h (by omega) ht
    omega

theorem persists {m : ℤ} (h : n ≤ m) (ht : C n x y) : C m x y := by
  have hh : n.toNat ≤ m.toNat := by omega
  unfold C at *
  generalize m.toNat = l at hh ⊢
  induction hh with
  | refl => exact ht
  | step _ ih => exact t_persist ih

@[simp] theorem zero_time (x y : ℤ) : ¬C 0 x y := by
  intro h
  have := bounds h
  omega

@[simp] theorem symmY (n x y : ℤ) : C n x (-y) ↔ C n x y := t_reflect_y _ _ _

@[simp] theorem symmX (n x y : ℤ) : C n (-x) y ↔ C n x y :=
  (symmY n (-x) y).symm.trans (t_neg _ _ _)

@[simp] theorem origin (n : ℤ) : C n 0 0 ↔ 1 ≤ n := by
  rw [C, diag]
  omega

theorem axisX (n : ℤ) (hx : x ≠ 0) : ¬C n x 0 := by
  by_cases ho : x%2 = 1
  · exact t_axis _ ho
  · have ha : ∀ k : ℕ, ¬T k x 0 := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        rw [t_vertical _ (by omega)]
        simp [ih, hx, Toothpick.One, t_axis k (x := x-1) (by omega), t_axis k (x := x+1) (by omega)]
    exact ha _

theorem evenAxisY (n : ℤ) (hy : y ≠ 0) (he : y%2 = 0) : ¬C n 0 y := by
  have ha : ∀ k : ℕ, ¬T k 0 y := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      have hr : T k (-1) y ↔ T k 1 y := by
        simpa [C] using symmX (k : ℤ) 1 y
      rw [t_vertical _ (by omega), show (0:ℤ)-1 = -1 by omega, hr]
      simp [ih, hy]
  exact ha _

theorem axisY (n : ℤ) (hy : 0 < y) : C n 0 y ↔ y = 1 ∧ 2 ≤ n := by
  by_cases he : y%2 = 0
  · exact iff_of_false (evenAxisY n (by omega) he) (by omega)
  · by_cases ho : y = 1
    · subst y
      have hh := diag_left n.toNat (i := 1) (by omega)
      rw [show (1:ℤ)-1 = 0 by omega] at hh
      unfold C
      rw [hh]
      omega
    · have ha : ¬ C n 0 y := by
        intro h
        rcases t_parent_y (by omega) h with h | h
        · exact evenAxisY n (y := y-1) (by omega) (by omega) h
        · exact evenAxisY n (y := y+1) (by omega) (by omega) h
      exact iff_of_false ha (by omega)

end Sieve
