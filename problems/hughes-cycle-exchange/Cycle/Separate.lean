import Cycle.Glue

/-!
# Forced first and last tags
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

variable {X : α}

def Separate (u v : List α) : Prop :=
  ∀ x a b, u = x::a → v = x::b → False

theorem Separate.force {m : Mask α}
    (hd : Separate (ins ((b,X)::m)) (base ((b,X)::m)))
    (hs : Same ((b,X)::m) s) :
    ∃ t, s = (b,X)::t ∧ Same m t := by
  cases s with
  | nil => have := hs.word; simp at this
  | cons a t =>
    obtain ⟨c,y⟩ := a
    have hh := hs.word
    simp at hh
    obtain ⟨rfl,hh⟩ := hh
    have he : b = c := by
      by_cases he : b = c
      · exact he
      apply False.elim
      cases b <;> cases c
      · contradiction
      · exact hd X (ins t) (base m) (by rw [hs.left]; simp [ins]) (by simp [base])
      · exact hd X (ins m) (base t) (by simp [ins]) (by rw [hs.right]; simp [base])
      contradiction
    subst c
    refine ⟨_,rfl,same_of_side hh ?_⟩
    intro a
    have hh := flip_side hs a
    by_cases h : b = a <;> simpa [h] using hh

theorem lower_first
    (hm : Best l r ((b,X)::m))
    (hd : Separate (ins ((b,X)::m)) (base ((b,X)::m)))
    (hc : 5 ≤ jumps l r ((b,X)::m))
    (hl : HasStep b r (ins m) (base m)) :
    Occurs l r (ins ((b,X)::m)) (base ((b,X)::m)) (jumps l r ((b,X)::m)-2) := by
  have hh : Best b r m := (Best.split (s:=[]) (t:=m) (b:=b) (X:=X) hm).2
  rw [jumps] at hc ⊢
  have := bit_le (l != b)
  obtain ⟨t,hu,hv,ht,hj⟩ := hl _ ⟨m,rfl,rfl,hh,rfl⟩ (by omega)
  have he := projection_join (s:=[]) (s':=[]) rfl rfl hu hv
  have hu' : ins ((b,X)::t) = ins ((b,X)::m) := he true b X
  have hv' : base ((b,X)::t) = base ((b,X)::m) := he false b X
  refine ⟨(b,X)::t,hu',hv',?_,by rw [jumps]; omega⟩
  intro s hs
  rw [←hu',←hv'] at hd
  obtain ⟨q,rfl,hq⟩ := hd.force hs
  rw [jumps,jumps]
  exact Nat.add_le_add_left (ht q hq) _

theorem Occurs.reverse (hh : Occurs l r u v n) :
    Occurs r l u.reverse v.reverse n := by
  obtain ⟨m,rfl,rfl,hm,rfl⟩ := hh
  exact ⟨m.reverse,read_reverse _ _,read_reverse _ _,hm.reverse,jump_mirror _ _ _⟩

theorem HasStep.reverse (hh : HasStep l r u v) : HasStep r l u.reverse v.reverse := by
  intro n ha hn
  have h := ha.reverse
  rw [List.reverse_reverse,List.reverse_reverse] at h
  exact (hh n h hn).reverse

theorem lower_different (hm : Best l r m) (hd : Separate (ins m) (base m))
    (hc : 5 ≤ jumps l r m)
    (ih : ∀ s t : Mask α, ∀ b : Bool, ∀ X : α,
      m = s++(b,X)::t → HasStep b r (ins t) (base t)) :
    Occurs l r (ins m) (base m) (jumps l r m-2) := by
  cases m with
  | nil =>
    have := bit_le (l != r)
    rw [jumps] at hc
    omega
  | cons a m =>
    obtain ⟨b,X⟩ := a
    exact lower_first hm hd hc (ih [] m b X rfl)

theorem lower_last (hm : Best l r m) (hd : Separate (ins m).reverse (base m).reverse)
    (hc : 5 ≤ jumps l r m)
    (ih : ∀ s t : Mask α, ∀ b : Bool, ∀ X : α,
      m = s++(b,X)::t → HasStep l b (ins s) (base s)) :
    Occurs l r (ins m) (base m) (jumps l r m-2) := by
  have hrev : Separate (ins m.reverse) (base m.reverse) := by
    simpa [ins,base] using hd
  have hh : Occurs r l (ins m.reverse) (base m.reverse) (jumps r l m.reverse-2) := by
    apply lower_different hm.reverse hrev (by rw [jump_mirror];exact hc)
    intro s t b X he
    have hv := congrArg List.reverse he
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.singleton_append] at hv
    have hw := (ih _ _ b X hv).reverse
    simpa [ins,base] using hw
  simpa [ins,base,jump_mirror] using hh.reverse

end Hughes.Cycle
