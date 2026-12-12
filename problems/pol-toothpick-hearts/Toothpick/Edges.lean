import Toothpick.Shapes

/-! Direct edge tests for rectangular faces of area two. -/

namespace Toothpick

/-- Unit vertical and horizontal edges based at the lower or left endpoint. -/
def V (n : ℕ) (u v : ℤ) := if (u+v)%2 = 0 then T n u v else T n u (v+1)
def H (n : ℕ) (u v : ℤ) := if (u+v)%2 = 1 then T n u v else T n (u+1) v

theorem vertical_iff (n : ℕ) (u v : ℤ) :
    V n u v ↔ (T n u v ∧ (u+v)%2 = 0) ∨ (T n u (v+1) ∧ (u+(v+1))%2 = 0) := by
  by_cases h : (u+v)%2 = 0
  · simp [V, h, show (u+(v+1))%2 ≠ 0 by omega]
  · simp [V, h, show (u+(v+1))%2 = 0 by omega]

theorem horizontal_iff (n : ℕ) (u v : ℤ) :
    H n u v ↔ (T n u v ∧ (u+v)%2 = 1) ∨ (T n (u+1) v ∧ (u+1+v)%2 = 1) := by
  by_cases h : (u+v)%2 = 1
  · simp [H, h, show (u+1+v)%2 ≠ 1 by omega]
  · simp [H, h, show (u+1+v)%2 = 1 by omega]

/-- The boundary has six unit edges and the separating edge is absent.
The last bit is true for width two and false for width one. -/
def Rectangle (n : ℕ) (u v : ℤ) : Bool → Prop
  | false =>
      V n u v ∧ V n u (v+1) ∧ V n (u+1) v ∧ V n (u+1) (v+1) ∧
      H n u v ∧ H n u (v+2) ∧ ¬H n u (v+1)
  | true =>
      H n u v ∧ H n (u+1) v ∧ H n u (v+1) ∧ H n (u+1) (v+1) ∧
      V n u v ∧ V n (u+2) v ∧ ¬V n (u+1) v

variable (n : ℕ) {u v : ℤ}

theorem narrow_even (h : (u+v)%2 = 0) :
    Rectangle n u v false ↔ Frame n (u+1) (v+1) .left := by
  simp only [Rectangle, Frame, Tall, V, H,
    show u+1-1 = u by omega, show v+1-1 = v by omega, show v+1+1 = v+2 by omega,
    show (u+1+(v+1))%2 = 0 by omega]
  split_ifs <;> first | omega | tauto

theorem narrow_odd (h : (u+v)%2 = 1) :
    Rectangle n u v false ↔ Frame n u (v+1) .right := by
  simp only [Rectangle, Frame, Tall, V, H,
    show v+1-1 = v by omega, show v+1+1 = v+2 by omega,
    show (u+(v+1))%2 = 0 by omega]
  split_ifs <;> first | omega | tauto

theorem short_even (h : (u+v)%2 = 0) :
    Rectangle n u v true ↔ Frame n (u+1) v .up := by
  simp only [Rectangle, Frame, Wide, V, H,
    show u+1-1 = u by omega, show u+1+1 = u+2 by omega,
    show (u+1+v)%2 = 1 by omega]
  split_ifs <;> first | omega | tauto

theorem short_odd (h : (u+v)%2 = 1) :
    Rectangle n u v true ↔ Frame n (u+1) (v+1) .down := by
  simp only [Rectangle, Frame, Wide, V, H,
    show v+1-1 = v by omega, show u+1-1 = u by omega, show u+1+1 = u+2 by omega,
    show (u+1+(v+1))%2 = 1 by omega]
  split_ifs <;> first | omega | tauto

end Toothpick
