import SemiBaxter.Witnesses

/-!
A cut separates adjacent pairs into internal pairs and the single pair
across the cut. This also accounts for the two end gaps.
-/

namespace SemiBaxter
open Family Side

def Inside (f : Family) (s : Side) (a w b : Word) : Prop :=
  ∀ l x y r, w = l ++ x :: y :: r → ¬ violation f s (a ++ l) x y (r ++ b)

def Across (f : Family) (s : Side) (l r : Word) : Prop :=
  ∀ p x y q, l = p ++ [x] → r = y :: q → ¬ violation f s p x y q

variable {f : Family} {s : Side} {p q l r : Word} {u v z : ℕ}

theorem avoid_append : Avoid f s (l ++ r) ↔
    Inside f s [] l r ∧ Inside f s l r [] ∧ Across f s l r := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro a x y b rfl
      exact h _ _ _ _ (by simp)
    · rintro a x y b rfl
      exact h _ _ _ _ (by simp)
    · rintro a x y b rfl rfl
      exact h _ _ _ _ (by simp)
  · rintro ⟨hl,hr,hm⟩ a x y b hw
    rcases List.append_eq_append_iff.mp hw with ⟨m,rfl,he⟩ | ⟨m,h1,h2⟩
    · simpa only [List.append_nil] using hr m x y b he
    cases m with
    | nil =>
      rw [List.append_nil] at h1
      subst l
      simpa only [List.append_nil] using hr [] x y b h2.symm
    | cons j m =>
      cases m with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl,h2⟩ := h2
        exact hm a x y b h1 h2.symm
      | cons k m =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl,rfl,rfl⟩ := h2
        exact hl a x y m h1

theorem inside_left (h : Extreme f z l) :
    Inside f s [] l (z :: r) ↔ Inside f s [] l r := by
  constructor
  · intro good a x y b hw
    subst l
    simp only [extreme_append, extreme_cons] at h
    rw [← violation_right h.2.1 h.2.2.1]
    exact good _ _ _ _ rfl
  · intro good a x y b hw
    subst l
    simp only [extreme_append, extreme_cons] at h
    rw [violation_right h.2.1 h.2.2.1]
    exact good _ _ _ _ rfl

theorem inside_right (h : Extreme f z r) :
    Inside f s (l ++ [z]) r [] ↔ Inside f s l r [] := by
  constructor
  · intro good a x y b hw
    subst r
    simp only [extreme_append, extreme_cons] at h
    rw [← violation_left h.2.1 h.2.2.1]
    simpa only [List.append_assoc, List.singleton_append] using good _ _ _ _ rfl
  · intro good a x y b hw
    subst r
    simp only [extreme_append, extreme_cons] at h
    rw [List.append_assoc, List.singleton_append, violation_left h.2.1 h.2.2.1]
    exact good _ _ _ _ rfl

theorem inside_cons :
    Inside f s l (z :: r) [] ↔
      Inside f s (l ++ [z]) r [] ∧
        (∀ y b, r = y :: b → ¬ violation f s l z y b) := by
  constructor
  · intro good
    constructor
    · rintro a x y b h
      simpa only [List.append_assoc, List.singleton_append] using
        good (z :: a) x y b (by simp [h])
    · rintro y b rfl
      simpa only [List.append_nil] using good [] z y b rfl
  · rintro ⟨h,g⟩ a x y b h1
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1
      obtain ⟨rfl,rfl⟩ := h1
      simpa only [List.append_nil] using g y b rfl
    | cons i a =>
      simp only [List.cons_append, List.cons.injEq] at h1
      obtain ⟨rfl,he⟩ := h1
      simpa only [List.append_assoc, List.singleton_append] using h a x y b he

theorem across_cons : Across f s l (z :: r) ↔
    ∀ a x, l = a ++ [x] → ¬ violation f s a x z r := by
  constructor
  · intro h a x ha
    exact h a x z r ha rfl
  · rintro h a x y b ha he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact h a x ha

end SemiBaxter
