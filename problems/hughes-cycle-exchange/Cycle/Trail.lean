import Cycle.Jumps

/-!
# Reading finite words on a path
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def initial (f : Nat → α) : Nat → List α
  | 0 => []
  | n+1 => initial f n ++ [f n]

def trail (g : Streams α) (h : Path) (n : Nat) : Mask α :=
  initial (fun i => (h (i+1),emit g h i)) n

def From (g : Streams α) (u v : List α) : Prop :=
  u = initial (g true) u.length ∧ v = initial (g false) v.length

def Reads (g : Streams α) (m : Mask α) : Prop :=
  ∀ b, readSide b m = initial (g b) (readSide b m).length

theorem From.reads (hs : From g u v) (hu : ins m = u) (hv : base m = v) : Reads g m := by
  intro b
  cases b
  · rw [show readSide false m = v from hv]; exact hs.2
  rw [show readSide true m = u from hu]; exact hs.1

@[simp] theorem initial_length (f : Nat → α) (n : Nat) : (initial f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initial,ih]

theorem initial_get (f : Nat → α) (hi : i < (initial f n).length) :
    (initial f n)[i] = f i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hlt : i < (initial f n).length
    · simp only [initial]
      rw [List.getElem_append_left hlt]
      exact ih hlt
    have he : i = n := by simp only [initial_length] at hi hlt; omega
    subst i
    simp only [initial]
    rw [List.getElem_append_right (by simp)]
    exact List.getElem_singleton _

@[simp] theorem trail_length (g : Streams α) (h : Path) (n : Nat) : (trail g h n).length = n :=
  initial_length _ n

theorem trail_succ (g : Streams α) (h : Path) (n : Nat) :
    trail g h (n+1) = trail g h n ++ [(h (n+1),emit g h n)] := rfl

theorem trail_get (hi : i < (trail g h n).length) :
    (trail g h n)[i] = (h (i+1),emit g h i) := initial_get _ hi

theorem trail_read (g : Streams α) (h : Path) (b : Bool) (n : Nat) :
    readSide b (trail g h n) = initial (g b) (mass h b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trail_succ,read_append,ih,read_cons,read_nil,mass]
    by_cases he : h (n+1) = b
    · simp [he,initial,emit,headAt]
    simp [he,bit]

theorem trail_reads (g : Streams α) (h : Path) (n : Nat) : Reads g (trail g h n) := by
  intro b
  rw [trail_read,initial_length]

theorem trail_jumps (g : Streams α) (h : Path) (n : Nat) (r : Bool) :
    jumps (h 0) r (trail g h n) = cost h n + bit (h n != r) := by
  induction n generalizing r with
  | zero => simp [trail,initial,cost,jumps]
  | succ n ih =>
    rw [trail_succ,jump_snoc,ih,cost]
    rfl

theorem trail_turns (g : Streams α) (h : Path) (n : Nat) :
    jumps (h 0) (h (n+1)) (trail g h n) = turns n h := trail_jumps _ _ _ _

theorem trail_same (hb : Balanced n h p) (ho : SameOutput n g h p) :
    Same (trail g h n) (trail g p n) := by
  apply same_of_side
  · apply List.ext_getElem (by simp)
    intro i hi hj
    unfold showWord
    rw [List.getElem_map,List.getElem_map,trail_get,trail_get]
    exact ho i (by simpa using hi)
  intro b
  rw [trail_read,trail_read,hb.at_side b]

theorem trail_equal (he : Same (trail g h n) (trail g p n)) :
    Balanced n h p ∧ SameOutput n g h p := by
  constructor
  · have hh := congrArg List.length (flip_side he true)
    simpa [trail_read] using hh
  intro i hi
  have ha : i < (showWord (trail g h n)).length := by simpa using hi
  have hb : i < (showWord (trail g p n)).length := by simpa using hi
  have hv : (showWord (trail g h n))[i] = (showWord (trail g p n))[i] := by
    exact getElem_congr_coll he.word
  unfold showWord at hv
  rw [List.getElem_map,List.getElem_map,trail_get,trail_get] at hv
  exact hv

end Hughes.Cycle
