import NoGap.Apart
import NoGap.Slides

/-!
Shared transitions and masks.

A repeated letter may occur in either word, or in both. The condition
only asks for uniqueness at the ends of a shared nonconstant bigram.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w : List α}

def Once (x : α) (u : List α) : Prop :=
  ∀ a b c, u ≠ a ++ x :: (b ++ x :: c)

def Clean (u v : List α) : Prop :=
  ∀ ⦃x y⦄, Edge x y u → Edge x y v → x ≠ y →
    Once x u ∧ Once x v ∧ Once y u ∧ Once y v

theorem Once.nodup (h : u.Nodup) (x : α) : Once x u := by
  intro a b c he
  subst u
  induction a with
  | nil => simp at h
  | cons z a ih => exact ih (List.nodup_cons.mp h).2

theorem Once.first (h : Once x (x :: u)) : x ∉ u := by
  intro hx
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  exact h [] a b rfl

theorem Once.pre (h : Once x (u ++ v)) : Once x u := by
  intro a b c he
  exact h a b (c++v) (by simp [he])

theorem Once.post (h : Once x (u ++ v)) : Once x v := by
  intro a b c he
  exact h (u++a) b c (by simp [he])

theorem Once.rev (h : Once x u) : Once x u.reverse := by
  intro a b c he
  exact h c.reverse b.reverse a.reverse (by simpa using congrArg List.reverse he)

theorem Clean.from_nodup (h : u.Nodup) (k : v.Nodup) : Clean u v :=
  fun _ _ _ _ _ => ⟨Once.nodup h _, Once.nodup k _, Once.nodup h _, Once.nodup k _⟩

theorem Clean.from_apart (h : Apart u v) : Clean u v :=
  fun _ _ hu hv ne => False.elim (ne (h hu hv))

theorem Clean.reverse (h : Clean u v) : Clean u.reverse v.reverse := by
  intro a b ha hb ne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h (x := b) (y := a)
    (by simpa using ha.reverse) (by simpa using hb.reverse) (Ne.symm ne)
  exact ⟨h₃.rev,h₄.rev,h₁.rev,h₂.rev⟩

theorem Clean.symm (h : Clean u v) : Clean v u := by
  intro a b ha hb ne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h hb ha ne
  exact ⟨h₂,h₁,h₄,h₃⟩

theorem Clean.pre {a b : List α} (h : Clean (u++a) (v++b)) : Clean u v := by
  intro x y hu hv ne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h (hu.post a) (hv.post b) ne
  exact ⟨h₁.pre,h₂.pre,h₃.pre,h₄.pre⟩

theorem Clean.post {a b : List α} (h : Clean (a++u) (b++v)) : Clean u v := by
  intro x y hu hv ne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h (hu.pre a) (hv.pre b) ne
  exact ⟨h₁.post,h₂.post,h₃.post,h₄.post⟩

def flip (m : Mask α) : Mask α := m.map fun p => (!p.1,p.2)
@[simp] theorem flip_nil : flip ([] : Mask α) = [] := rfl
@[simp] theorem flip_cons (b : Bool) (x : α) (l : Mask α) :
    flip ((b,x)::l) = (!b,x)::flip l := rfl
@[simp] theorem flip_append (m n : Mask α) : flip (m++n) = flip m ++ flip n :=
  List.map_append
@[simp] theorem flip_flip (m : Mask α) : flip (flip m) = m := by
  induction m with
  | nil => rfl
  | cons a m ih => rcases a with ⟨b,x⟩; simp [ih]
@[simp] theorem flip_word (m : Mask α) : showWord (flip m) = showWord m := by
  induction m with
  | nil => rfl
  | cons a m ih => rcases a with ⟨b,x⟩; simp [ih]
@[simp] theorem read_flip (m : Mask α) (b : Bool) :
    readSide b (flip m) = readSide (!b) m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rcases a with ⟨c,x⟩
    cases b <;> cases c <;> simp_all

theorem same_refl (m : Mask α) : Same m m := ⟨rfl,rfl,rfl⟩

theorem same_app (h : Same l m) (k : Same r n) : Same (l++r) (m++n) := by
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases k with ⟨k₁,k₂,k₃⟩
  constructor <;> simp_all [ins,base]

theorem same_cancel (h : Same (l++r) (m++n)) (k : Same l m) : Same r n := by
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases k with ⟨k₁,k₂,k₃⟩
  constructor <;> simp_all [ins,base]

theorem same_size (h : Same m n) : m.length = n.length := by
  simpa using congrArg List.length h.word

@[simp] theorem ink_append (b : Bool) (u v : List α) :
    ink b (u++v) = ink b u ++ ink b v := List.map_append
@[simp] theorem ink_reverse (b : Bool) (u : List α) :
    (ink b u).reverse = ink b u.reverse := List.map_reverse.symm
@[simp] theorem ink_len (b : Bool) (u : List α) : (ink b u).length = u.length :=
  List.length_map _

theorem same_read (h : Same m n) (b : Bool) : readSide b m = readSide b n := by
  cases b
  · exact h.right
  · exact h.left

end Hughes.Gap.Shared
