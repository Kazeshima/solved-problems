import Shared.Basics

/-!
Switches between the two sources, including the two boundary tags.
Both external tags are V when counting twice the insertion cost.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {m n l r : Mask α} {u : List α} {a b c d : Bool}

def ch (a b : Bool) : Nat := if a = b then 0 else 1

@[simp] theorem ch_rfl (a : Bool) : ch a a = 0 := by simp [ch]
@[simp] theorem ch_not (a : Bool) : ch a (!a) = 1 := by cases a <;> rfl
@[simp] theorem ch_not' (a : Bool) : ch (!a) a = 1 := by cases a <;> rfl
@[simp] theorem ch_flip (a b : Bool) : ch (!a) (!b) = ch a b := by cases a <;> cases b <;> rfl

theorem ch_le (a b : Bool) : ch a b ≤ 1 := by simp [ch]; split <;> omega
theorem ch_symm (a b : Bool) : ch a b = ch b a := by cases a <;> cases b <;> rfl

def hd (m : Mask α) (b : Bool) : Bool :=
  match m with
  | [] => b
  | (a,_)::_ => a

def tl (b : Bool) (m : Mask α) : Bool := hd m.reverse b

def walk (a : Bool) (m : Mask α) (b : Bool) : Nat :=
  match m with
  | [] => ch a b
  | (x,_)::m => ch a x + walk x m b

@[simp] theorem hd_nil (b : Bool) : hd ([] : Mask α) b = b := rfl
@[simp] theorem hd_cons (a b : Bool) (x : α) (m : Mask α) : hd ((a,x)::m) b = a := rfl
@[simp] theorem tl_nil (b : Bool) : tl b ([] : Mask α) = b := rfl
@[simp] theorem tl_snoc (b c : Bool) (x : α) (m : Mask α) :
    tl b (m++[(c,x)]) = c := by simp [tl]
@[simp] theorem tl_cons (b c : Bool) (x : α) (m : Mask α) :
    tl b ((c,x)::m) = tl c m := by
  simp only [tl,List.reverse_cons]
  cases m.reverse with
  | nil => rfl
  | cons a r => rcases a with ⟨d,y⟩; rfl

@[simp] theorem walk_nil (a b : Bool) : walk a ([] : Mask α) b = ch a b := rfl
@[simp] theorem walk_cons (a b c : Bool) (x : α) (m : Mask α) :
    walk a ((b,x)::m) c = ch a b + walk b m c := rfl

@[simp] theorem hd_append (m n : Mask α) (b : Bool) :
    hd (m++n) b = hd m (hd n b) := by
  cases m with
  | nil => rfl
  | cons a m => rcases a with ⟨c,x⟩; rfl

@[simp] theorem tl_append (m n : Mask α) (b : Bool) :
    tl b (m++n) = tl (tl b m) n := by simp [tl]

@[simp] theorem hd_rev (b : Bool) (m : Mask α) : hd m.reverse b = tl b m := rfl
@[simp] theorem tl_rev (b : Bool) (m : Mask α) : tl b m.reverse = hd m b := by simp [tl]

theorem hd_def (h : m ≠ []) (a b : Bool) : hd m a = hd m b := by
  cases m with
  | nil => contradiction
  | cons z r => rcases z with ⟨c,x⟩; rfl

theorem tl_def (h : m ≠ []) (a b : Bool) : tl a m = tl b m :=
  hd_def (by simpa) _ _

theorem walk_snoc (a b c : Bool) (x : α) (m : Mask α) :
    walk a (m++[(b,x)]) c = walk a m b + ch b c := by
  induction m generalizing a with
  | nil => rfl
  | cons z m ih => rcases z with ⟨d,y⟩; simp [ih,Nat.add_assoc]

@[simp] theorem walk_rev (a b : Bool) (m : Mask α) : walk a m.reverse b = walk b m a := by
  induction m generalizing a b with
  | nil => exact ch_symm _ _
  | cons z m ih =>
    rcases z with ⟨d,y⟩
    rw [List.reverse_cons, walk_snoc, ih, walk_cons, ch_symm d, Nat.add_comm]

@[simp] theorem walk_flip (a b : Bool) (m : Mask α) :
    walk a (flip m) b = walk (!a) m (!b) := by
  induction m generalizing a with
  | nil => simp
  | cons z m ih =>
    rcases z with ⟨d,y⟩
    simp [ih]
    cases a <;> cases d <;> simp [ch]

theorem walk_app (a b : Bool) (m n : Mask α) :
    walk a (m++n) b = walk a m (tl a m) + walk (tl a m) n b := by
  induction m generalizing a with
  | nil => simp
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    simp only [List.cons_append, walk_cons, tl_cons]
    rw [ih, Nat.add_assoc]

theorem walk_app' (a b : Bool) (m n : Mask α) :
    walk a (m++n) b = walk a m (hd n b) + walk (hd n b) n b := by
  have h := walk_app b a n.reverse m.reverse
  rw [← List.reverse_append, walk_rev] at h
  simpa [Nat.add_comm] using h

theorem walk_mid (a b : Bool) (l m r : Mask α) :
    walk a (l++m++r) b =
      walk a l (tl a l) + walk (tl a l) m (hd r b) + walk (hd r b) r b := by
  rw [walk_app' a b (l++m) r, walk_app a _ l m]

theorem walk_cost (a : Bool) (m : Mask α) :
    walk a m false = 2 * starts a m + ch a false := by
  induction m generalizing a with
  | nil => simp [starts]
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    rw [walk_cons,starts,ih]
    cases a <;> cases c <;> simp [toll,ch] <;> omega

theorem walk_start (a b c : Bool) (m : Mask α) :
    walk a m b ≤ walk c m b + 1 := by
  cases m with
  | nil => exact Nat.le_trans (ch_le _ _) (by omega)
  | cons z m =>
    rcases z with ⟨d,x⟩
    simp only [walk_cons]
    have := ch_le a d
    omega

theorem walk_end (a b c : Bool) (m : Mask α) :
    walk a m b ≤ walk a m c + 1 := by
  simpa using walk_start b a c m.reverse

theorem walk_ink (h : u ≠ []) (a b c : Bool) :
    walk a (ink b u) c = ch a b + ch b c := by
  induction u generalizing a with
  | nil => contradiction
  | cons x u ih =>
    cases u with
    | nil => rfl
    | cons y u =>
      rw [ink_cons, walk_cons, ih (by simp)]
      simp

theorem hd_ink (h : u ≠ []) (a b : Bool) : hd (ink a u) b = a := by
  cases u <;> simp_all

theorem tl_ink (h : u ≠ []) (a b : Bool) : tl a (ink b u) = b := by
  simp only [tl, ink_reverse]
  exact hd_ink (by simpa) _ _

theorem walk_prefix (h : u ≠ []) (a b c : Bool) (r : Mask α) :
    walk a (ink b u ++ r) c = ch a b + walk b r c := by
  rw [walk_app, tl_ink h, walk_ink h]
  simp

end Hughes.Gap.Shared
