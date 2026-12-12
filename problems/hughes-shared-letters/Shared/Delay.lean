import Shared.Local

/-!
Between two visits to the same grid vertex, the mask taking tag b
first has a positive lead in that tag. Given local separation
of the shared prefix, both queues of unmatched letters are identical.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {b : Bool}

inductive Burst (b : Bool) : Nat → Mask α → Prop
  | stop : Burst b 0 []
  | push {k : Nat} {m : Mask α} (x : α) (h : Burst b (k+2) m) :
      Burst b (k+1) ((b,x)::m)
  | pop {k : Nat} {m : Mask α} (x : α) (h : Burst b k m) :
      Burst b (k+1) ((!b,x)::m)

theorem bool_cases (a b : Bool) : a = b ∨ a = !b := by
  cases a <;> cases b <;> simp

private theorem aligned (h : showWord l = showWord r)
    (hu : readSide b r = readSide b l)
    (hv : readSide (!b) l = readSide (!b) r) : Same l r := by
  cases b
  · exact ⟨h,hv,hu.symm⟩
  · exact ⟨h,hu.symm,hv⟩

set_option maxHeartbeats 600000 in
theorem recover (b : Bool) (hw : showWord l = showWord r)
    (hu : readSide b r = s ++ readSide b l)
    (hv : readSide (!b) l = s ++ readSide (!b) r)
    (hc : Aligned (readSide b r) (readSide (!b) l)) :
    ∃ m p q, l = m++p ∧ r = flip m++q ∧ Same p q ∧ Burst b s.length m := by
  induction l generalizing r s with
  | nil =>
    cases r with
    | nil =>
      cases s with
      | nil => exact ⟨[],[],[],rfl,rfl,same_refl _,.stop⟩
      | cons => simp at hu
    | cons => simp at hw
  | cons k l ih =>
    cases s with
    | nil => exact ⟨[],_,_,rfl,rfl,aligned hw hu hv,.stop⟩
    | cons z s =>
      cases r with
      | nil => simp at hw
      | cons h r =>
        rcases k with ⟨d,x⟩
        rcases h with ⟨e,y⟩
        obtain ⟨rfl,hw'⟩ : x = y ∧ showWord l = showWord r := List.cons.inj hw
        rcases bool_cases d b with dh|dh <;> subst d <;> rcases bool_cases e b with eh|eh <;> subst e
        · simp at hu
          obtain ⟨hz,he⟩ := hu
          subst z
          have ha : readSide b ((b,x)::r) = (x::s) ++ readSide b ((b,x)::l) := by
            simp [he]
          exact ((hc ha hv).1 x (by simp) (readSide b l) (by simp)).elim
        · simp at hu hv hc
          have hu' : readSide b r = ((z::s)++[x]) ++ readSide b l := by simpa using hu
          have hv' : readSide (!b) l = ((z::s)++[x]) ++ readSide (!b) r := by simpa using hv
          obtain ⟨m,p,q,rfl,rfl,h,hb⟩ := ih hw' hu' hv' hc
          refine ⟨(b,x)::m,p,q,rfl,rfl,h,.push x ?_⟩
          simpa using hb
        · simp at hu hv hc
          obtain ⟨hz,hu'⟩ := hu
          subst z
          obtain ⟨m,p,q,rfl,rfl,h,hb⟩ := ih hw' hu' hv.2 hc.tail
          exact ⟨(!b,x)::m,p,q,rfl,by simp,h,.pop x hb⟩
        · simp at hv
          obtain ⟨hz,he⟩ := hv
          subst z
          have ha : readSide (!b) ((!b,x)::l) = (x::s) ++ readSide (!b) ((!b,x)::r) := by
            simp [he]
          exact ((hc hu ha).2 x (by simp) (readSide (!b) r) (by simp)).elim

end Hughes.Gap.Shared
