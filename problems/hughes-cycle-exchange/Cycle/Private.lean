import Cycle.Small

/-!
# Splitting at a private letter

A marked letter may occur repeatedly on its own side. Its ordinal among
all visible copies of that letter pins the split in every competing mask.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

variable {X : α}

theorem count_visible [DecidableEq α] (hn : X ∉ readSide (!b) m) :
    (showWord m).count X = (readSide b m).count X := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    by_cases h : c = b
    · subst c
      have hh : X ∉ readSide (!b) m := by cases b <;> simpa using hn
      simp [List.count_cons,ih hh]
    have he := same_or_not h
    have hh : X ∉ readSide (!b) m ∧ X ≠ x := by
      rw [read_cons, if_pos he] at hn
      simp at hn
      exact ⟨hn.2,hn.1⟩
    simp [List.count_cons,h,ih hh.1,Ne.symm hh.2]

theorem same_occurrence [DecidableEq α] {a b c d : List α}
    (he : a ++ X::b = c ++ X::d) (hc : a.count X = c.count X) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp_all
    | cons h c =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      rw [←he.1] at hc
      simp [List.count_cons] at hc
  | cons x a ih =>
    cases c with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      rw [he.1] at hc
      simp [List.count_cons] at hc
    | cons y c =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      simp only [List.count_cons,Nat.add_right_cancel_iff] at hc
      obtain ⟨rfl,rfl⟩ := ih he hc
      exact ⟨rfl,rfl⟩

theorem word_split (he : showWord m = u ++ X::v) :
    ∃ (s t : Mask α) (b : Bool), m = s ++ (b,X)::t ∧ showWord s = u ∧ showWord t = v := by
  induction u generalizing m with
  | nil =>
    cases m with
    | nil => simp at he
    | cons a m =>
      obtain ⟨b,y⟩ := a
      simp at he
      exact ⟨[],m,b,by simp [he.1],rfl,he.2⟩
  | cons x u ih =>
    cases m with
    | nil => simp at he
    | cons a m =>
      obtain ⟨b,y⟩ := a
      simp at he
      obtain ⟨s,t,c,rfl,hs,ht⟩ := ih he.2
      exact ⟨(b,y)::s,t,c,rfl,by simp [he.1,hs],ht⟩

theorem read_member (b : Bool) (hc : X ∈ readSide b m) :
    X ∈ showWord m := by
  induction m with
  | nil => simp at hc
  | cons a m ih =>
    obtain ⟨c,y⟩ := a
    by_cases h : c = b
    · simp [h] at hc
      rcases hc with rfl | hh
      · simp
      simp [ih hh]
    simp [h] at hc
    simp [ih hc]

theorem projecting (hh : X ∈ showWord m) : ∃ b, X ∈ readSide b m := by
  induction m with
  | nil => simp at hh
  | cons a m ih =>
    obtain ⟨c,y⟩ := a
    simp at hh
    rcases hh with rfl | hv
    · exact ⟨c,by simp⟩
    obtain ⟨b,hb⟩ := ih hv
    refine ⟨b,?_⟩
    by_cases h : c = b <;> simp [h,hb]

theorem mask_length (s : Mask α) (b : Bool) :
    s.length = (readSide b s).length + (readSide (!b) s).length := by
  rw [mask_size]
  cases b
  · exact Nat.add_comm _ _
  rfl

theorem split_private
    (hx : X ∉ readSide (!b) (s ++ (b,X)::t))
    (hm : Same (s ++ (b,X)::t) m) :
    ∃ s' t', m = s' ++ (b,X)::t' ∧ Same s s' ∧ Same t t' := by
  classical
  have he := hm.word.symm
  rw [word_append,word_cons] at he
  obtain ⟨s',t',c,rfl,hs,ht⟩ := word_split he
  have hx' := hx
  rw [flip_side hm (!b)] at hx'
  have hc : c = b := by
    by_cases he : c = b
    · exact he
    simp [same_or_not he] at hx'
  subst c
  have hl : X ∉ readSide (!b) s := by
    rw [read_append] at hx
    exact fun h => hx (List.mem_append_left _ h)
  have hl' : X ∉ readSide (!b) s' := by
    rw [read_append] at hx'
    exact fun h => hx' (List.mem_append_left _ h)
  have hc : (readSide b s).count X = (readSide b s').count X := by
    rw [←count_visible hl,←count_visible hl',hs]
  have hb := flip_side hm b
  simp only [read_append,read_cons,if_true] at hb
  obtain ⟨h₁,h₂⟩ := same_occurrence hb hc
  have hn := flip_side hm (!b)
  have hne : b ≠ (!b) := by cases b <;> decide
  simp only [read_append,read_cons,if_neg hne] at hn
  have he : s'.length = s.length := by simpa using congrArg List.length hs
  rw [mask_length s' b, mask_length s b,h₁] at he
  obtain ⟨h₃,h₄⟩ := List.append_inj hn (by omega)
  refine ⟨s',t',rfl,same_of_side hs.symm ?_,same_of_side ht.symm ?_⟩
  · intro a
    by_cases ha : a = b
    · subst a; exact h₁
    rw [same_or_not ha]
    exact h₃
  intro a
  by_cases ha : a = b
  · subst a; exact h₂
  rw [same_or_not ha]
  exact h₄

end Hughes.Cycle
