import SemiBaxter.Patterns

/-!
Normal words of a partially commutative monoid. The operation inserts
one block past the initial string of strictly larger blocks. Transitivity
makes the two insertion operators commute for comparable blocks.
-/

noncomputable section
namespace SemiBaxter.Trace
open Classical

variable {α : Type}

def Clear (R : α → α → Prop) (a : α) (w : List α) : Prop :=
  ∀ b t, w = b :: t → ¬ R a b

def Normal (R : α → α → Prop) : List α → Prop
  | [] => True
  | a :: w => Clear R a w ∧ Normal R w

def bubble (R : α → α → Prop) (a : α) : List α → List α
  | [] => [a]
  | b :: w => if R a b then b :: bubble R a w else a :: b :: w

def normalize (R : α → α → Prop) : List α → List α
  | [] => []
  | a :: w => bubble R a (normalize R w)

variable {R : α → α → Prop} {a b : α} {u w : List α}

@[simp] theorem clear_cons : Clear R a (b :: w) ↔ ¬ R a b := by simp [Clear]
@[simp] theorem clear_nil : Clear R a [] := by simp [Clear]

theorem bubble_perm (R : α → α → Prop) (a : α) (w : List α) :
    (bubble R a w).Perm (a :: w) := by
  induction w with
  | nil => exact .refl _
  | cons b w ih =>
    rw [bubble]
    split
    · exact (ih.cons b).trans (.swap _ _ _)
    · exact .refl _

theorem normalize_perm (R : α → α → Prop) (w : List α) :
    (normalize R w).Perm w := by
  induction w with
  | nil => exact .refl _
  | cons a w ih => exact (bubble_perm R a _).trans (ih.cons a)

theorem normal_fixed (h : Normal R w) : normalize R w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Normal] at h
    rw [normalize, ih h.2]
    cases w with
    | nil => rfl
    | cons b w => rw [bubble, if_neg (clear_cons.mp h.1)]

structure Strict (R : α → α → Prop) : Prop where
  asymm : ∀ {a b}, R a b → ¬ R b a
  trans : ∀ {a b c}, R a b → R b c → R a c

variable (h : Strict R)
include h

theorem bubble_normal (a : α) (hw : Normal R w) : Normal R (bubble R a w) := by
  induction w with
  | nil => simp [bubble, Normal]
  | cons b w ih =>
    rw [Normal] at hw
    rw [bubble]
    split
    next hab =>
      rw [Normal]
      refine ⟨?_,ih hw.2⟩
      cases w with
      | nil => exact clear_cons.mpr (h.asymm hab)
      | cons c t =>
        rw [bubble]
        split
        · exact clear_cons.mpr (clear_cons.mp hw.1)
        · exact clear_cons.mpr (h.asymm hab)
    next hab => exact ⟨clear_cons.mpr hab,hw⟩

theorem normalize_normal (w : List α) : Normal R (normalize R w) := by
  induction w with
  | nil => trivial
  | cons a w ih => exact bubble_normal h a ih

theorem bubble_comm (hab : R a b) (w : List α) :
    bubble R a (bubble R b w) = bubble R b (bubble R a w) := by
  induction w with
  | nil =>
    simp only [bubble, if_pos hab, if_neg (h.asymm hab)]
  | cons c w ih =>
    by_cases hbc : R b c
    · have hac := h.trans hab hbc
      simp only [bubble, if_pos hbc, if_pos hac, ih]
    · by_cases hac : R a c
      · simp only [bubble, if_neg hbc, if_pos hac, if_pos hab]
      · simp only [bubble, if_neg hbc, if_neg hac, if_pos hab, if_neg (h.asymm hab)]

omit h in
theorem normalize_left (he : normalize R u = normalize R w) (s : List α) :
    normalize R (s ++ u) = normalize R (s ++ w) := by
  induction s with
  | nil => exact he
  | cons b s ih => rw [List.cons_append, List.cons_append, normalize, normalize, ih]

theorem rev_bubble (a : α) (w u : List α) :
    normalize R ((bubble R a w).reverse ++ u) = normalize R (w.reverse ++ a :: u) := by
  induction w generalizing u with
  | nil => simp [bubble]
  | cons b w ih =>
    rw [bubble]
    split
    next hab =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [ih]
      apply normalize_left
      exact bubble_comm h hab (normalize R u)
    next => simp

theorem rev_normalize (w u : List α) :
    normalize R ((normalize R w).reverse ++ u) = normalize R (w.reverse ++ u) := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    rw [normalize, rev_bubble h, ih]
    simp

theorem reverse_involution (hw : Normal R w) :
    normalize R (normalize R w.reverse).reverse = w := by
  simpa only [List.append_nil, List.reverse_reverse, normal_fixed hw] using
    rev_normalize h w.reverse []

end SemiBaxter.Trace
