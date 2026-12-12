import SemiBaxter.Update

/-!
Run from left to right, recording a list at each gap. Legal cuts of the
word correspond, in order, to *all* cuts of its active-letter list. The
two orientations differ only in which end gap is always available.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Side

variable {α β γ : Type}

def gaps (F : List α → List α → List β) (p : List α) : List α → List β
  | [] => F p []
  | x :: r => F p (x :: r) ++ gaps F (p ++ [x]) r

def tailGaps (F : List α → List α → List β) (p : List α) : List α → List β
  | [] => []
  | x :: r => F (p ++ [x]) r ++ tailGaps F (p ++ [x]) r

theorem gaps_tail (F : List α → List α → List β) (p w : List α) :
    gaps F p w = F p w ++ tailGaps F p w := by
  induction w generalizing p with
  | nil => simp [gaps,tailGaps]
  | cons x r ih => rw [gaps, ih, tailGaps]

theorem gaps_map (F : List α → List α → List β) (g : β → γ) (p w : List α) :
    (gaps F p w).map g = gaps (fun a b => (F a b).map g) p w := by
  induction w generalizing p with
  | nil => rfl
  | cons x r ih => rw [gaps, List.map_append, ih, gaps]

theorem gaps_congr {F G : List α → List α → List β} {p w : List α}
    (h : ∀ a b, w = a ++ b → F (p ++ a) b = G (p ++ a) b) :
    gaps F p w = gaps G p w := by
  induction w generalizing p with
  | nil => simpa [gaps] using h [] [] rfl
  | cons x r ih =>
    rw [gaps, gaps, show F p (x :: r) = G p (x :: r) by simpa using h [] _ rfl]
    apply congrArg (_ ++ ·)
    apply ih
    rintro a b rfl
    simpa using h (x :: a) b rfl

def Tracks (f : Family) (s : Side) (F : Word → Word → List β)
    (G : Bits → Bits → List β) (p : Word) (q : Bits) (w : Word) : Prop :=
  ∀ a b, w = a ++ b → F (p ++ a) b =
    if Legal f s (p ++ a) b then G (q ++ tags f p a b) (tags f (p ++ a) b []) else []

variable {f : Family} {s : Side} {p w : Word} {q : Bits}
  {F : Word → Word → List β} {G : Bits → Bits → List β}

theorem Tracks.start (h : Tracks f s F G p q w) :
    F p w = if Legal f s p w then G q (tags f p w []) else [] := by
  simpa only [tags, List.append_nil] using h [] w rfl

theorem Tracks.drop {x : ℕ} (h : Tracks f s F G p q (x :: w)) :
    Tracks f s F G (p ++ [x]) (q ++ tag f p x w) w := by
  rintro a b rfl
  simpa only [tags, List.append_assoc, List.singleton_append, List.nil_append] using
    h (x :: a) b rfl

theorem Tracks.before (h : Tracks f Side.before F G p q w) :
    gaps F p w = gaps G q (tags f p w []) := by
  induction w generalizing p q with
  | nil => rw [gaps, h.start, if_pos legal_before_nil, tags, gaps]
  | cons x w ih =>
    rw [gaps, h.start, ih h.drop, tags, List.append_nil]
    by_cases ha : active f p x w
    · rw [if_pos (legal_before.mpr ha), tag, if_pos ha, List.singleton_append, gaps]
    · rw [if_neg (mt legal_before.mp ha), tag, if_neg ha, List.nil_append, List.nil_append,
        List.append_nil]

theorem Tracks.after (h : Tracks f Side.after F G p q w) :
    tailGaps F p w = tailGaps G q (tags f p w []) := by
  induction w generalizing p q with
  | nil => rfl
  | cons x w ih =>
    rw [tailGaps, h.drop.start, ih h.drop, tags, List.append_nil]
    by_cases ha : active f p x w
    · rw [if_pos (legal_after.mpr ha), tag, if_pos ha, List.singleton_append, tailGaps]
    · rw [if_neg (mt legal_after.mp ha), tag, if_neg ha, List.nil_append, List.nil_append,
        List.append_nil]

theorem Tracks.all (h : Tracks f s F G [] [] w) :
    gaps F [] w = gaps G [] (tape f w) := by
  cases s with
  | before => exact h.before
  | after => rw [gaps_tail, h.start, if_pos legal_after_nil, h.after, gaps_tail G, tape]

end SemiBaxter
