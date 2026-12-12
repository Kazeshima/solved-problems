import Toothpick.Straight
import Toothpick.Rectangles

/-! Edges and faces computed directly from the two-orientation process. -/

namespace Toothpick

def actualV (p : Pattern) (x y : ℤ) := (p x y).vertical ∨ (p x (y+1)).vertical
def actualH (p : Pattern) (x y : ℤ) := (p x y).horizontal ∨ (p (x+1) y).horizontal

theorem actualV_iff (n : ℕ) (u v : ℤ) : actualV (ordinary n) u v ↔ V n u v := by
  rw [actualV, vertical_iff, ordinary_eq, ordinary_eq]
  rfl

theorem actualH_iff (n : ℕ) (u v : ℤ) : actualH (ordinary n) u v ↔ H n u v := by
  rw [actualH, horizontal_iff, ordinary_eq, ordinary_eq]
  rfl

def Face (p : Pattern) (u v : ℤ) : Bool → Prop
  | false =>
      actualV p u v ∧ actualV p u (v+1) ∧ actualV p (u+1) v ∧ actualV p (u+1) (v+1) ∧
      actualH p u v ∧ actualH p u (v+2) ∧ ¬actualH p u (v+1)
  | true =>
      actualH p u v ∧ actualH p (u+1) v ∧ actualH p u (v+1) ∧ actualH p (u+1) (v+1) ∧
      actualV p u v ∧ actualV p (u+2) v ∧ ¬actualV p (u+1) v

def faces (p : Pattern) : Set Room := {a | Face p a.1 a.2.1 a.2.2}

theorem faces_eq (n : ℕ) : faces (ordinary n) = rectangles n := by
  ext a
  obtain ⟨u,v,b⟩ := a
  change Face (ordinary n) u v b ↔ Rectangle n u v b
  cases b <;> simp only [Face, Rectangle, actualV_iff, actualH_iff]

end Toothpick
