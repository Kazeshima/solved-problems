import Dyadic.Cover

/-!
A label consists of the path to a cross, its arm and its exponent.
At rank r the allowed labels satisfy path.length + exponent < r.
-/

namespace Sieve

/-- Order-free side lengths. -/
def Size (a : Box) (p q : ℤ) := (a.w = p ∧ a.h = q) ∨ (a.w = q ∧ a.h = p)

def thickness (central : Bool) (d : Dir) : ℤ :=
  match central, d with
  | false, .W | false, .S => 1
  | _, _ => 2

theorem chart_size (c : Bool) (k : ℤ) (d : Dir) {a : Box} {p q : ℤ} (h : Size a p q) :
    Size (chart c k d a) p q := by
  cases c <;> cases d <;>
    simp only [Size, Box.w, Box.h, chart, Box.mirrorX, Box.mirrorY, Box.move, Box.turn] at * <;> omega

theorem part_size (c : Bool) (d : Dir) (k p : ℤ) :
    Size (part c k d p) p (thickness c d) := by
  cases c <;> cases d <;>
    simp only [Size, Box.w, Box.h, part, thickness, east, north, westArm, southArm,
      Box.mirrorX, Box.mirrorY, Box.move] <;> omega

def locate (c : Bool) (r : ℕ) (path : List Dir) (d : Dir) (i : ℕ) : Box :=
  match path with
  | [] => part c (2^r) d (2^i)
  | e::u => chart c (2^r) e (locate false (r-1) u d i)

def localMode (c : Bool) : List Dir → Bool
  | [] => c
  | _::_ => false

theorem locate_size (c : Bool) (r : ℕ) (u : List Dir) (d : Dir) (i : ℕ) :
    Size (locate c r u d i) (2^i) (thickness (localMode c u) d) := by
  induction u generalizing c r with
  | nil => exact part_size c d _ _
  | cons e u ih =>
    rw [locate]
    have hm : localMode false u = localMode c (e::u) := by cases u <;> rfl
    rw [← hm]
    exact chart_size _ _ _ (ih _ _)

theorem locate_allowed (c : Bool) (r : ℕ) (u : List Dir) (d : Dir) (i : ℕ) :
    (locate c r u d i).Allowed := by
  have ht : ∀ (c : Bool) (d : Dir), Power (thickness c d) ∧ thickness c d ≤ 2 := by
    intro b a
    cases b <;> cases a <;> simp only [thickness] <;>
      exact ⟨by first | exact power 0 | exact power 1, by omega⟩
  have hm := ht (localMode c u) d
  unfold Box.Allowed
  rcases locate_size c r u d i with ⟨hw,hh⟩ | ⟨hw,hh⟩
  · rw [hw,hh]
    exact ⟨power i, hm.1, .inr hm.2⟩
  · rw [hw,hh]
    exact ⟨hm.1, power i, .inl hm.2⟩

end Sieve
