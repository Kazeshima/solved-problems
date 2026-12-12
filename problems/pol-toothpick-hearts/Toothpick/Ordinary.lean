import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Tauto

/-!
Length-two toothpicks, with the original vertical toothpick centered at the origin.
An integer point is the center of a vertical stick on even parity, or a horizontal
one on odd parity. Exactly one incident predecessor exposes a free center.
-/

namespace Toothpick

def One (a b : Prop) : Prop := (a ∧ ¬b) ∨ (b ∧ ¬a)

theorem one_flip (a b : Prop) : One a b ↔ One b a := or_comm

@[simp] theorem one_self (a : Prop) : One a a ↔ False := by unfold One; tauto

def T : ℕ → ℤ → ℤ → Prop
  | 0, _, _ => False
  | n+1, x, y => T n x y ∨ x = 0 ∧ y = 0 ∨
    if (x+y)%2 = 0 then One (T n (x-1) y) (T n (x+1) y)
    else One (T n x (y-1)) (T n x (y+1))

theorem t_vertical (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    T (n+1) x y ↔ T n x y ∨ x = 0 ∧ y = 0 ∨ One (T n (x-1) y) (T n (x+1) y) := by
  rw [T, if_pos he]

theorem t_horizontal (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    T (n+1) x y ↔ T n x y ∨ One (T n x (y-1)) (T n x (y+1)) := by
  rw [T, if_neg (by omega), or_iff_right (by omega : ¬(x = 0 ∧ y = 0))]

theorem t_persist {n : ℕ} {x y : ℤ} (h : T n x y) : T (n+1) x y := by
  rw [T]
  exact Or.inl h

theorem t_parent_x {n : ℕ} {x y : ℤ} (he : (x+y)%2 = 0) (h : T n x y) :
    x = 0 ∧ y = 0 ∨ T n (x-1) y ∨ T n (x+1) y := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [t_vertical n he] at h
    rcases h with old | root | ⟨hl, _⟩ | ⟨hr, _⟩
    · exact (ih old).imp_right (Or.imp t_persist t_persist)
    · exact .inl root
    · exact .inr (.inl (t_persist hl))
    · exact .inr (.inr (t_persist hr))

theorem t_parent_y {n : ℕ} {x y : ℤ} (ho : (x+y)%2 = 1) (h : T n x y) :
    T n x (y-1) ∨ T n x (y+1) := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [t_horizontal n ho] at h
    rcases h with old | ⟨hd, _⟩ | ⟨hu, _⟩
    · exact (ih old).imp t_persist t_persist
    · exact .inl (t_persist hd)
    · exact .inr (t_persist hu)

theorem t_neg (n : ℕ) (x y : ℤ) : T n (-x) (-y) ↔ T n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    by_cases he : (x+y)%2 = 0
    · rw [t_vertical _ (by omega), t_vertical _ he, ih, show -x-1 = -(x+1) by omega,
          show -x+1 = -(x-1) by omega, ih, ih, one_flip]
      simp
    · rw [t_horizontal _ (by omega), t_horizontal _ (by omega), ih, show -y-1 = -(y+1) by omega,
          show -y+1 = -(y-1) by omega, ih, ih, one_flip]

theorem t_reflect_y (n : ℕ) (x y : ℤ) : T n x (-y) ↔ T n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    by_cases he : (x+y)%2 = 0
    · rw [t_vertical _ (by omega), t_vertical _ he, ih, ih, ih]
      simp
    · rw [t_horizontal _ (by omega), t_horizontal _ (by omega), ih, show -y-1 = -(y+1) by omega,
          show -y+1 = -(y-1) by omega, ih, ih, one_flip]

theorem t_axis (n : ℕ) {x : ℤ} (ho : x%2 = 1) : ¬T n x 0 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rw [t_horizontal _ (by omega), show (0:ℤ)-1 = -1 by omega, t_reflect_y, show (0:ℤ)+1 = 1 by omega]
    simp [ih]

end Toothpick
