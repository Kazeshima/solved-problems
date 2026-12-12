import Toothpick.Ordinary

/-!
Derive the parity recurrence from the exposed-endpoint definition, allowing
both orientations at every lattice point before proving the parity invariant.
-/

namespace Toothpick

structure Sticks where
  vertical : Prop
  horizontal : Prop

abbrev Pattern := ℤ → ℤ → Sticks

/-- At a free point the two old centers and the two endpoints parallel
to the proposed new stick are all absent. Exactly one other endpoint is present. -/
def place (m l r d u : Sticks) : Sticks :=
  let free := ¬m.vertical ∧ ¬m.horizontal
  ⟨m.vertical ∨ free ∧ ¬d.vertical ∧ ¬u.vertical ∧ One l.horizontal r.horizontal,
   m.horizontal ∨ free ∧ ¬l.horizontal ∧ ¬r.horizontal ∧ One d.vertical u.vertical⟩

def ordinary : ℕ → Pattern
  | 0 => fun _ _ => ⟨False, False⟩
  | 1 => fun x y => ⟨x = 0 ∧ y = 0, False⟩
  | n+2 => fun x y =>
    place (ordinary (n+1) x y)
      (ordinary (n+1) (x-1) y) (ordinary (n+1) (x+1) y)
      (ordinary (n+1) x (y-1)) (ordinary (n+1) x (y+1))

def encoded (n : ℕ) (x y : ℤ) : Sticks :=
  ⟨T n x y ∧ (x+y)%2 = 0, T n x y ∧ (x+y)%2 = 1⟩

theorem seeded (n : ℕ) : T (n+1) 0 0 := by
  rw [T]
  exact .inr (.inl ⟨rfl, rfl⟩)

theorem encoded_vertical {n : ℕ} (hn : 0 < n) {x y : ℤ} (he : (x+y)%2 = 0) :
    T (n+1) x y ↔ T n x y ∨ One (T n (x-1) y) (T n (x+1) y) := by
  rw [t_vertical _ he]
  have h : x = 0 ∧ y = 0 → T n x y := by
    rintro ⟨rfl, rfl⟩
    cases n with
    | zero => omega
    | succ k => exact seeded k
  tauto

theorem encoded_step {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    place (encoded n x y) (encoded n (x-1) y) (encoded n (x+1) y)
      (encoded n x (y-1)) (encoded n x (y+1)) = encoded (n+1) x y := by
  by_cases he : (x+y)%2 = 0
  · simp [place, encoded, encoded_vertical hn he, he,
      show (x+y)%2 ≠ 1 by omega, show (x-1+y)%2 = 1 by omega,
      show (x+1+y)%2 = 1 by omega, show (x+(y-1))%2 ≠ 0 by omega,
      show (x+(y+1))%2 ≠ 0 by omega]
    tauto
  · have ho : (x+y)%2 = 1 := by omega
    simp [place, encoded, t_horizontal n ho, he, ho,
      show (x-1+y)%2 ≠ 1 by omega, show (x+1+y)%2 ≠ 1 by omega,
      show (x+(y-1))%2 = 0 by omega, show (x+(y+1))%2 = 0 by omega]
    tauto

theorem ordinary_eq (n : ℕ) (x y : ℤ) : ordinary n x y = encoded n x y := by
  cases n with
  | zero => simp [ordinary, encoded, T]
  | succ k =>
    induction k generalizing x y with
    | zero =>
      simp [ordinary, encoded, T, One]
      omega
    | succ k ih =>
      rw [ordinary]
      dsimp only
      rw [ih, ih, ih, ih, ih, encoded_step (by omega)]

end Toothpick
