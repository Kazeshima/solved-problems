import SemiBaxter.Sites

/-!
For A we mark the left-to-right maxima and for B the right-to-left
minima. The tag list contains one Boolean per active letter only.
The two exterior words describe the original context of the segment.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Side

abbrev Bits := List Bool

def tag (f : Family) (l : Word) (x : ℕ) (r : Word) : Bits :=
  if active f l x r then [if marked f l x r then true else false] else []

def tags (f : Family) (a : Word) : Word → Word → Bits
  | [], _ => []
  | x :: w, b => tag f a x (w ++ b) ++ tags f (a ++ [x]) w b

def tape (f : Family) (w : Word) : Bits := tags f [] w []

variable {f : Family} {l r w : Word} {x z : ℕ}

theorem tag_marked (h : marked f l x r) : tag f l x r = [true] := by
  rw [tag, if_pos (marked_active h), if_pos h]

theorem tag_extreme (h : Extreme f z (l ++ r)) : tag f l z r = [true] :=
  tag_marked (extreme_marked h)

@[simp] theorem true_tag : true ∈ tag f l x r ↔ marked f l x r := by
  by_cases h : marked f l x r
  · simp [tag_marked h, h]
  · simp [tag, h]

theorem tags_append (f : Family) (a l r b : Word) :
    tags f a (l ++ r) b = tags f a l (r ++ b) ++ tags f (a ++ l) r b := by
  induction l generalizing a with
  | nil => simp [tags]
  | cons x l ih => simp only [List.cons_append, tags, ih (a ++ [x]), List.append_assoc,
      List.singleton_append, List.nil_append]

theorem tape_append (f : Family) (l r : Word) :
    tape f (l ++ r) = tags f [] l r ++ tags f l r [] := by
  rw [tape, tags_append]
  simp

theorem tape_insert (h : Extreme f z (l ++ r)) :
    tape f (l ++ z :: r) =
      tags f [] l (z :: r) ++ true :: tags f (l ++ [z]) r [] := by
  rw [tape_append, tags, List.append_nil, tag_extreme h, List.singleton_append]

theorem active_suffix {a b : Word} (h : Extreme f z (l ++ x :: r)) :
    active f (a ++ z :: b) x r ↔ active f (a ++ b) x r := by
  cases f with
  | B => rfl
  | A =>
    constructor
    · intro ha he
      obtain ⟨i,hi,j,hj,h1,h2⟩ := he
      exact ha ⟨i,((List.Sublist.cons z (List.Sublist.refl b)).append_left a).subset hi,
        j,hj,h1,h2⟩
    · intro ha he
      obtain ⟨i,hi,j,hj,h1,h2⟩ := he
      refine ha ⟨i,?_,j,hj,h1,h2⟩
      rw [List.mem_append, List.mem_cons] at hi
      rcases hi with hh | rfl | hh
      · exact List.mem_append_left _ hh
      · exact False.elim (Nat.lt_asymm h2 (h j (List.mem_append_right _ (.tail _ hj))))
      · exact List.mem_append_right _ hh

theorem bits_suffix (f : Family) (a b r : Word) (z : ℕ) (h : Extreme f z r) :
    tags f (a ++ z :: b) r [] =
      match f with
      | A => List.replicate (tags A (a ++ b) r []).length false
      | B => tags B (a ++ b) r [] := by
  induction r generalizing b with
  | nil => cases f <;> simp [tags]
  | cons x r ih =>
    rw [extreme_cons] at h
    have act := active_suffix (l := []) (a := a) (b := b) (x := x)
      (z := z) (f := f) (r := r) (by simpa using h)
    rw [tags, List.append_nil, List.append_assoc, List.cons_append, ih _ h.2]
    cases f with
    | A =>
      have hn : ¬ marked A (a ++ z :: b) x r := by
        intro hm
        exact (Nat.not_le.mpr h.1) (hm z (by simp))
      by_cases hx : active A (a ++ b) x r
      · simp [tags, tag, act, hx, hn, List.replicate_succ]
      · simp [tags, tag, act, hx]
    | B =>
      change _ ++ tags B (a ++ (b ++ [x])) r [] = tags B (a ++ b) (x :: r) []
      rw [tags, List.append_nil, List.append_assoc]
      rfl

theorem suffixA (l r : Word) (z : ℕ) (h : Extreme A z r) :
    tags A (l ++ [z]) r [] = List.replicate (tags A l r []).length false := by
  simpa using bits_suffix A l [] r z h

theorem suffixB (l r : Word) (z : ℕ) (h : Extreme B z r) :
    tags B (l ++ [z]) r [] = tags B l r [] := by
  simpa using bits_suffix B l [] r z h

end SemiBaxter
