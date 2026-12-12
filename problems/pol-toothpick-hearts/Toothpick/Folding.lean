import Toothpick.Steps

/-! Exact reconstruction of both versions of the arc automaton. -/

namespace Toothpick

theorem q_step (strict : Bool) (n : ℕ) (u v : ℤ) :
    Q strict (n+1+2) u v =
    advance strict (Q strict (n+2) u v) (Q strict (n+2) (u-1) v)
      (Q strict (n+2) (u+1) v) (Q strict (n+2) u (v-1)) (Q strict (n+2) u (v+1)) := by
  rw [Q]

theorem Fold.next {strict : Bool} {n : ℕ} (h : Fold strict n) : Fold strict (n+1) := by
  constructor
  · intro x y hxy
    rw [q_step, h.side x y hxy, h.side (x-1) y (by omega), h.side x (y+1) (by omega)]
    by_cases hw : x = y
    · subst y
      rw [show x-1+1 = x by omega, h.line, h.line]
      exact advance_wall strict n x
    · rw [show x-1+1 = x+1-1 by omega, h.side (x+1) y (by omega),
          h.side x (y-1) (by omega)]
      by_cases he : (x+y)%2 = 0
      · exact advance_inner_even strict n (by omega) he
      · exact advance_inner_odd strict n (by omega)
  · intro i
    rw [q_step, h.line, q_reflect strict (n+2) i (i+1), q_reflect strict (n+2) (i-1) i,
        h.side i i (by omega)]
    have hu : Q strict (n+2) i (i+1) = sheet n (i+1) (i+1) := by
      have hh := h.side (i+1) (i+1) (by omega)
      rwa [show i+1-1 = i by omega] at hh
    rw [hu]
    exact advance_seam strict n i

theorem folding (strict : Bool) (n : ℕ) : Fold strict n := by
  induction n with
  | zero => exact fold_zero strict
  | succ n ih => exact ih.next

theorem q_side (strict : Bool) (n : ℕ) {x y : ℤ} (h : x ≤ y) :
    Q strict (n+2) (x-1) y = sheet n x y :=
  (folding strict n).side x y h

theorem q_line (strict : Bool) (n : ℕ) (i : ℤ) :
    Q strict (n+2) i i = seam n i :=
  (folding strict n).line i

theorem q_formula (strict : Bool) (n : ℕ) (u v : ℤ) :
    Q strict (n+2) u v =
      if u < v then sheet n (u+1) v
      else if v < u then (sheet n (v+1) u).flip
      else seam n u := by
  split
  · have hs := q_side strict n (x := u+1) (y := v) (by omega)
    rwa [show u+1-1 = u by omega] at hs
  · split
    · rw [q_reflect strict (n+2) v u]
      have hs := q_side strict n (x := v+1) (y := u) (by omega)
      rw [show v+1-1 = v by omega] at hs
      rw [hs]
    · have h : u = v := by omega
      subst v
      exact q_line strict n u

/-- The extra vacancy check in the geometric rule never changes the answer. -/
theorem johnston_eq (n : ℕ) : Q false n = Q true n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      funext u v
      rw [q_formula, q_formula]

end Toothpick
