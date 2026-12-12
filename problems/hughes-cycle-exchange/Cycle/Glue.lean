import Cycle.Private

/-!
# Reducing across a pinned cut
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

variable {X : α}

theorem split_tag (h : X ∈ readSide b m) :
    ∃ s t : Mask α, m = s ++ (b,X)::t := by
  induction m with
  | nil => simp at h
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    by_cases hc : c = b
    · simp [hc] at h
      rcases h with rfl | hh
      · exact ⟨[],m,by rw [hc];rfl⟩
      obtain ⟨s,t,rfl⟩ := ih hh
      exact ⟨(c,x)::s,t,rfl⟩
    simp [hc] at h
    obtain ⟨s,t,rfl⟩ := ih h
    exact ⟨(c,x)::s,t,rfl⟩

theorem same_split {s' t' : Mask α} (hs : Same s s') (ht : Same t t') (b : Bool) (x : α) :
    Same (s++(b,x)::t) (s'++(b,x)::t') := by
  apply same_of_side
  · simp [hs.word,ht.word]
  intro a
  simp [flip_side hs a,flip_side ht a]

theorem Best.split (hm : Best l r (s ++ (b,X)::t)) :
    Best l b s ∧ Best b r t := by
  constructor
  · intro s' hs
    have := hm _ (same_split hs (same_refl t) b X)
    rw [jump_append,jump_append] at this
    omega
  intro t' ht
  have := hm _ (same_split (same_refl s) ht b X)
  rw [jump_append,jump_append] at this
  omega

theorem Best.glue (hs : Best l b s) (ht : Best b r t)
    (hx : X ∉ readSide (!b) (s ++ (b,X)::t)) : Best l r (s ++ (b,X)::t) := by
  intro m hm
  obtain ⟨s',t',rfl,h₁,h₂⟩ := split_private hx hm
  rw [jump_append,jump_append]
  exact Nat.add_le_add (hs _ h₁) (ht _ h₂)

theorem projection_join {s' t' : Mask α} (hs : ins s' = ins s) (hs' : base s' = base s)
    (ht : ins t' = ins t) (ht' : base t' = base t) (a b : Bool) (x : α) :
    readSide a (s'++(b,x)::t') = readSide a (s++(b,x)::t) := by
  unfold ins at hs ht
  unfold base at hs' ht'
  cases a <;> simp [hs,hs',ht,ht']

theorem lower_private
    (hm : Best l r (s ++ (b,X)::t))
    (hx : X ∉ readSide (!b) (s ++ (b,X)::t))
    (hc : 5 ≤ jumps l r (s ++ (b,X)::t))
    (hl : HasStep l b (ins s) (base s))
    (hr : HasStep b r (ins t) (base t)) :
    Occurs l r (ins (s++(b,X)::t)) (base (s++(b,X)::t))
      (jumps l r (s ++ (b,X)::t)-2) := by
  obtain ⟨hs,ht⟩ := hm.split
  rw [jump_append] at hc ⊢
  by_cases hh : 3 ≤ jumps l b s
  · obtain ⟨s',hs₁,hs₂,hb,hj⟩ := hl _ ⟨s,rfl,rfl,hs,rfl⟩ hh
    have he := projection_join (t:=t) (t':=t) hs₁ hs₂ rfl rfl
    refine ⟨s'++(b,X)::t,he true b X,he false b X,hb.glue ht ?_,?_⟩
    · rw [he]; exact hx
    rw [jump_append];omega
  obtain ⟨t',ht₁,ht₂,hb,hj⟩ := hr _ ⟨t,rfl,rfl,ht,rfl⟩ (by omega)
  have he := projection_join (s:=s) (s':=s) rfl rfl ht₁ ht₂
  refine ⟨s++(b,X)::t',he true b X,he false b X,hs.glue hb ?_,?_⟩
  · rw [he]; exact hx
  rw [jump_append];omega

end Hughes.Cycle
