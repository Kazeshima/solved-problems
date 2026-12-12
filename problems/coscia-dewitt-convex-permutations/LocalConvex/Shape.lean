import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-! Local convexity and the orientation of a nontrivial permutation.
We label the entries from zero. All predicates concern ordinary lists. -/

namespace LocalConvex
open List
open scoped Classical
noncomputable section

/-- The second difference is at most `k` at each internal position. -/
def Good (k : ℕ) (p : List ℕ) : Prop :=
  ∀ (l : List ℕ) (a b c : ℕ) (r : List ℕ), p = l ++ a :: b :: c :: r → a + c ≤ 2*b + k

def Start (p : List ℕ) : Prop := ∃ t, p = 0 :: t
def IsPerm (k n : ℕ) (p : List ℕ) : Prop := p ~ range n ∧ Good k p

def permutations (k n : ℕ) : Finset (List ℕ) :=
  ((range n).permutations.toFinset).filter (Good k)

/-- The coefficient of the ordinary generating function in the conjecture. -/
def count (k n : ℕ) : ℕ := (permutations k n).card

variable {a b c k n : ℕ} {p q : List ℕ}

@[simp] theorem mem_permutations : p ∈ permutations k n ↔ IsPerm k n p := by
  simp [permutations, IsPerm, List.mem_permutations]

theorem Good.drop (h : Good k (p ++ q)) : Good k q := by
  intro l a b c r e
  apply h (p ++ l) _ _ _ r
  rw [e, append_assoc]

theorem Good.tail (h : Good k (a :: p)) : Good k p :=
  Good.drop (p := [a]) h

theorem good_cons : Good k (a :: b :: c :: p) ↔
    a + c ≤ 2*b + k ∧ Good k (b :: c :: p) := by
  refine ⟨fun h => ⟨h [] _ _ _ p rfl, h.tail⟩, ?_⟩
  rintro ⟨h,g⟩ l x y z r e
  cases l with
  | nil => simp at e; obtain ⟨rfl,rfl,rfl,_⟩ := e; exact h
  | cons w t => exact g t _ _ _ r (cons.inj e).2

theorem good_short (h : p.length ≤ 2) : Good k p := by
  intro l a b c r e
  rw [e] at h
  simp at h
  omega

theorem Good.rev (h : Good k p) : Good k p.reverse := by
  intro l a b c r e
  have he : p = r.reverse ++ c :: b :: a :: l.reverse := by
    simpa [reverse_append, append_assoc] using congrArg List.reverse e
  have := h _ _ _ _ _ he
  omega

@[simp] theorem good_reverse : Good k p.reverse ↔ Good k p :=
  ⟨fun h => by simpa using h.rev, Good.rev⟩

@[simp] theorem good_succ : Good k (p.map Nat.succ) ↔ Good k p := by
  induction p with
  | nil => simp
  | cons a t ih =>
    match t with
    | [] => exact iff_of_true (good_short (by simp)) (good_short (by simp))
    | [b] => exact iff_of_true (good_short (by simp)) (good_short (by simp))
    | b :: c :: r =>
      simp only [map_cons] at ih ⊢
      rw [good_cons, good_cons, ih]
      exact and_congr (by omega) Iff.rfl

theorem IsPerm.rev (h : IsPerm k n p) : IsPerm k n p.reverse :=
  ⟨(reverse_perm p).trans h.1, h.2.rev⟩

theorem IsPerm.length (h : IsPerm k n p) : p.length = n := by
  simpa using h.1.length_eq

/-- For the two relevant parameters the least element is an endpoint. -/
theorem ends (hk : k ≤ 2) (h : IsPerm k (n+1) p) : Start p ∨ Start p.reverse := by
  obtain ⟨l,r,rfl⟩ := append_of_mem (h.1.mem_iff.mpr (show 0 ∈ range (n+1) by simp))
  cases hl : l.reverse with
  | nil =>
    have : l = [] := by simpa using congrArg List.reverse hl
    subst l
    exact .inl ⟨r,rfl⟩
  | cons x s =>
    have le : l = s.reverse ++ [x] := by simpa using congrArg List.reverse hl
    cases r with
    | nil => exact .inr ⟨l.reverse, by simp⟩
    | cons y t =>
      rw [le, append_assoc] at h
      have hb := h.2 s.reverse x 0 y t rfl
      have hn := h.1.nodup_iff.mpr nodup_range
      have hu : (x :: 0 :: y :: t).Nodup := (nodup_append.mp hn).2.1
      simp only [nodup_cons, mem_cons, not_or] at hu
      omega

theorem ends_exclusive (h : IsPerm k (n+2) p) (e : Start p) : ¬Start p.reverse := by
  obtain ⟨q,rfl⟩ := e
  have hq : q ≠ [] := by
    have := h.length
    intro he
    simp [he] at this
  have nz := (nodup_cons.mp (h.1.nodup_iff.mpr nodup_range)).1
  rintro ⟨r,he⟩
  cases eq : q.reverse with
  | nil => exact hq (by simpa using congrArg List.reverse eq)
  | cons x t =>
    simp [eq] at he
    have hx : x ∈ q.reverse := by simp [eq]
    exact nz (he.1 ▸ mem_reverse.mp hx)

end
end LocalConvex
