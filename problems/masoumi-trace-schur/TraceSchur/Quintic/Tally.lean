import TraceSchur.Quintic.Gram

/-! # Exact collection of coefficients

An integer-valued table is a sparse binary tree indexed by the bits of the
word code, least significant bit first. Its semantics is a linear combination
of the values of an arbitrary real-valued test function.
-/

namespace TraceSchur.Quintic

inductive Tally where
  | empty
  | node (z : ℤ) (left right : Tally)

namespace Tally

def add : Tally → Tally → Tally
  | empty, t => t
  | t, empty => t
  | node z l r, node w m n => node (z + w) (add l m) (add r n)

def one : ℕ → ℕ → ℤ → Tally
  | 0, _, z => node z empty empty
  | d + 1, k, z =>
    if k % 2 = 0 then node 0 (one d (k / 2) z) empty
    else node 0 empty (one d (k / 2) z)

def isZero : Tally → Bool
  | empty => true
  | node z l r => decide (z = 0) && l.isZero && r.isZero

def collect {α : Type*} (l : List α) (F : α → Tally) :=
  l.foldr (fun a t => add (F a) t) empty

noncomputable section

def eval : Tally → (ℕ → ℝ) → ℝ
  | empty, _ => 0
  | node z l r, f => (z : ℝ) * f 0 + eval l (fun i => f (2 * i)) +
      eval r (fun i => f (2 * i + 1))

theorem eval_add (s t : Tally) (f : ℕ → ℝ) :
    (add s t).eval f = s.eval f + t.eval f := by
  induction s generalizing t f with
  | empty => simp [add, eval]
  | node z l r hl hr =>
    cases t with
    | empty => simp [add, eval]
    | node w m n =>
      simp only [add, eval, Int.cast_add, hl, hr]
      ring

theorem eval_collect {α : Type*} (l : List α) (F : α → Tally) (f : ℕ → ℝ) :
    (collect l F).eval f = total l (fun i => (F i).eval f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (add (F a) (collect l F)).eval f = _
    rw [eval_add, ih, total_cons]

theorem eval_one (d k : ℕ) (z : ℤ) (f : ℕ → ℝ) (hk : k < 2 ^ d) :
    (one d k z).eval f = z * f k := by
  induction d generalizing k f with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, one, eval]
  | succ d ih =>
    rw [pow_succ] at hk
    have h : k / 2 < 2 ^ d := by omega
    rw [one]
    split
    · simp [eval, ih _ _ h, show 2 * (k / 2) = k by omega]
    · simp [eval, ih _ _ h, show 2 * (k / 2) + 1 = k by omega]

theorem sound {s : Tally} (h : s.isZero = true) (f : ℕ → ℝ) : s.eval f = 0 := by
  induction s generalizing f with
  | empty => rfl
  | node z l r hl hr =>
    simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [eval, h.1.1, hl h.1.2, hr h.2]

end
end Tally
end TraceSchur.Quintic
