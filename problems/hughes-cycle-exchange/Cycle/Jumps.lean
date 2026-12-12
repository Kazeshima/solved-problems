import Cycle.Period
import NoGap.Cost

/-!
# Counting turns of labelled masks

The two exterior tags can be chosen independently. The ordinary insertion
cost uses false at both ends.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def jumps (l r : Bool) : Mask α → Nat
  | [] => bit (l != r)
  | (b,_)::m => bit (l != b) + jumps b r m

def Best (l r : Bool) (m : Mask α) : Prop :=
  ∀ s, Same m s → jumps l r m ≤ jumps l r s

def Occurs (l r : Bool) (u v : List α) (c : Nat) : Prop :=
  ∃ m : Mask α, ins m = u ∧ base m = v ∧ Best l r m ∧ jumps l r m = c

def HasStep (l r : Bool) (u v : List α) : Prop :=
  ∀ c, Occurs l r u v c → 3 ≤ c → Occurs l r u v (c-2)

theorem best_exists (l r : Bool) (m : Mask α) : ∃ t, Same m t ∧ Best l r t := by
  obtain ⟨t,ht,hs⟩ := smallest (P:=Same m) (jumps l r) ⟨m,rfl,rfl,rfl⟩
  refine ⟨t,ht,?_⟩
  intro s h
  exact hs s ⟨ht.word.trans h.word,ht.left.trans h.left,ht.right.trans h.right⟩

theorem jump_append (m s : Mask α) (l r b : Bool) (x : α) :
    jumps l r (m ++ (b,x)::s) = jumps l b m + jumps b r s := by
  induction m generalizing l with
  | nil => rfl
  | cons h m ih =>
    obtain ⟨c,y⟩ := h
    simp only [List.cons_append,jumps,ih,Nat.add_assoc]

theorem jump_snoc (m : Mask α) (l r b : Bool) (x : α) :
    jumps l r (m ++ [(b,x)]) = jumps l b m + bit (b != r) :=
  jump_append m [] l r b x

theorem jump_mirror (m : Mask α) (l r : Bool) : jumps r l m.reverse = jumps l r m := by
  induction m generalizing l with
  | nil => cases l <;> cases r <;> rfl
  | cons h m ih =>
    obtain ⟨b,x⟩ := h
    rw [List.reverse_cons,jump_snoc,ih,jumps,Nat.add_comm]
    cases l <;> cases b <;> rfl

theorem jump_side (m : Mask α) (l : Bool) : jumps l false m = 2 * starts l m + bit l := by
  induction m generalizing l with
  | nil => cases l <;> rfl
  | cons h m ih =>
    obtain ⟨b,x⟩ := h
    rw [jumps,ih,starts]
    cases l <;> cases b <;> simp [bit,toll] <;> omega

theorem jump_even (m : Mask α) : jumps false false m = 2 * starts false m := by
  simp [jump_side]

theorem jump_parity (m : Mask α) (l r : Bool) : jumps l r m % 2 = bit (l != r) := by
  induction m generalizing l with
  | nil => cases l <;> cases r <;> rfl
  | cons h m ih =>
    obtain ⟨b,x⟩ := h
    rw [jumps,Nat.add_mod,ih]
    cases b <;> cases l <;> cases r <;> decide

theorem flip_side (h : Same m s) (b : Bool) : readSide b m = readSide b s := by
  cases b
  · exact h.right
  · exact h.left

theorem same_of_side (hw : showWord m = showWord s)
    (hs : ∀ b, readSide b m = readSide b s) : Same m s := ⟨hw,hs _,hs _⟩

theorem same_size (hh : Same m s) : m.length = s.length := by
  rw [mask_size m,mask_size s,hh.left,hh.right]

theorem same_refl (m : Mask α) : Same m m := ⟨rfl,rfl,rfl⟩

theorem same_trans (h₁ : Same m s) (h₂ : Same s t) : Same m t :=
  ⟨h₁.word.trans h₂.word,h₁.left.trans h₂.left,h₁.right.trans h₂.right⟩

theorem same_append (h₁ : Same m s) (t : Mask α) : Same (m++t) (s++t) := by
  apply same_of_side
  · simp [h₁.word]
  intro b
  simp [flip_side h₁ b]

theorem Best.reverse (hm : Best l r m) : Best r l m.reverse := by
  intro s hs
  have hh := hs.reverse
  rw [List.reverse_reverse] at hh
  rw [jump_mirror,←jump_mirror s]
  exact hm _ hh

end Hughes.Cycle
