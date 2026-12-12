import ConvexGrowth.Seam
import Mathlib.Data.List.Perm.Subperm

/-! Width at a cut. A walk is a list of departure labels plus its final
destination. A cycle lists each vertex once and ends back at the start. -/
namespace ConvexGrowth
open List

def down (t x y : ℕ) := if y < t ∧ t ≤ x then 1 else 0
def up (t x y : ℕ) := down t y x
def low (t x : ℕ) := if x < t then 1 else 0

def walk (cost : ℕ → ℕ → ℕ) (z : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: p => cost x (p.headD z) + walk cost z p

def Blocked (t b z : ℕ) (p : List ℕ) :=
  ∀ l x s, p=l++x::s → s.headD z < t → t ≤ x → x < b

def strip (t b : ℕ) (p : List ℕ) :=
  (p.filter (fun x => decide (t ≤ x ∧ x < b))).length

variable {p q : List ℕ} {t b z x y : ℕ}

theorem low_balance (t x y : ℕ) :
    up t x y + low t y = down t x y + low t x := by
  unfold up down low
  split_ifs <;> omega

theorem walk_balance (t z : ℕ) (p : List ℕ) :
    walk (up t) z p + low t z = walk (down t) z p + low t (p.headD z) := by
  induction p with
  | nil => simp [walk]
  | cons x p ih =>
    have := low_balance t x (p.headD z)
    simp only [walk,headD_cons]
    omega

theorem down_le_strip (hp : Blocked t b z p) : walk (down t) z p ≤ strip t b p := by
  induction p with
  | nil => simp [walk,strip]
  | cons x p ih =>
    have ht : Blocked t b z p := by
      intro l y s he
      exact hp (x::l) y s (by rw [he]; rfl)
    have hh := ih ht
    have hu := hp [] x p rfl
    unfold strip at hh ⊢
    rw [walk,filter_cons,down]
    simp only [decide_eq_true_eq]
    split_ifs <;> (try simp only [length_cons]) <;> omega

theorem strip_append (t b : ℕ) (p q : List ℕ) :
    strip t b (p++q) = strip t b p + strip t b q := by
  simp [strip]

theorem strip_le (hp : p.Nodup) : strip t b p ≤ b-t := by
  have hh : p.filter (fun x => decide (t ≤ x ∧ x < b)) ⊆ range' t (b-t) := by
    intro x hx
    have ha := of_decide_eq_true (mem_filter.mp hx).2
    exact mem_range'.mpr ⟨x-t,by omega,by omega⟩
  have := ((hp.filter _).subperm hh).length_le
  simpa only [strip,length_range'] using this

end ConvexGrowth
