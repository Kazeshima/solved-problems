import ConvexGrowth.Width

/-! No cut gets wider when a free end is joined across a
nested edge, with or without a change of connected components. -/
namespace ConvexGrowth
open List

variable {p q : List ℕ} {a b t u v z : ℕ}

theorem cross_comm (t u v : ℕ) : cross t u v = cross t v u := by
  simp [cross,up,Nat.add_comm]

theorem cross_lower (hu : u ≤ a) (hv : a ≤ v) (t : ℕ) :
    cross t a u ≤ cross t v u := by
  unfold cross up down
  split_ifs <;> omega

theorem walk_append (f : ℕ → ℕ → ℕ) (z : ℕ) (p q : List ℕ) :
    walk f z (p++q) = walk f (q.headD z) p + walk f z q := by
  induction p with
  | nil => simp [walk]
  | cons a p ih =>
    rw [cons_append,walk,ih,walk,Nat.add_assoc]
    cases p <;> rfl

theorem walk_reverse (t a b : ℕ) (p : List ℕ) :
    walk (cross t) b (a::p) = walk (cross t) a (b::p.reverse) := by
  induction p generalizing a with
  | nil => simpa [walk] using cross_comm t a b
  | cons x p ih =>
    rw [walk,headD_cons,ih,reverse_cons,← cons_append,walk_append]
    simp only [headD_cons,walk,headD_nil,Nat.add_zero]
    rw [cross_comm t a,Nat.add_comm]

theorem rotate_width (t z : ℕ) (p q : List ℕ) (hu : u ≤ a) (hv : a ≤ v) :
    walk (cross t) z (v::p.reverse ++ a::u::q) ≤
    walk (cross t) z (a::p ++ v::u::q) := by
  rw [walk_append,walk_append,headD_cons,headD_cons,← walk_reverse]
  exact Nat.add_le_add_left (Nat.add_le_add_right (cross_lower hu hv t) _) _

theorem create_width (t z : ℕ) (p q : List ℕ) (hu : u ≤ a) (hv : a ≤ v) :
    closedWidth t (a::p ++ [u]) + walk (cross t) z (v::q) ≤
    walk (cross t) z (a::p ++ u::v::q) := by
  unfold closedWidth
  rw [walk_append,walk_append,headD_cons,headD_cons]
  simp only [cons_append,headD_cons,walk,headD_nil,Nat.add_zero]
  have hh := cross_lower hu hv t
  rw [cross_comm t u a,cross_comm t u v]
  omega

theorem absorb_width (t z : ℕ) (p q : List ℕ) (hu : u ≤ a) (hv : a ≤ v) :
    walk (cross t) z (v::p ++ u::a::q) ≤
    closedWidth t (v::p ++ [u]) + walk (cross t) z (a::q) := by
  unfold closedWidth
  rw [walk_append,walk_append,headD_cons,headD_cons]
  simp only [cons_append,headD_cons,walk,headD_nil,Nat.add_zero]
  have hh := cross_lower hu hv t
  rw [cross_comm t u a,cross_comm t u v]
  omega

end ConvexGrowth
