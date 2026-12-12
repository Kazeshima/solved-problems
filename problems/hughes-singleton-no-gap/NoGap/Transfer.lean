import NoGap.Rigid
import NoGap.Cost

/-!
# An adjacent exchange costs at most one

Locate the required tags inside the two runs adjoining the cut,
delete them, and reinsert in the opposite order at the cut.
This works for any witness mask of the initial word, even if its
tags at the cut itself are unsuitable.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r m n : Mask α} {b : Bool}

private theorem rotate (x : α) (k : Nat) (w : List α) :
    run x k ++ x::w = x::(run x k++w) := by
  have hh := congrArg (· ++ w) ((run_end x k).symm.trans (run_succ x k))
  simpa using hh

theorem Same.extract_front (h : Same ((b,x)::l) m)
    (hd : Apart (ins ((b,x)::l)) (base ((b,x)::l))) :
    ∃ a c, m = a ++ (b,x)::c ∧ Same l (a++c) := by
  obtain ⟨k,c,rfl⟩ := h.early hd
  refine ⟨ink (!b) (run x k),c,rfl,?_⟩
  obtain ⟨hw,hu,hv⟩ := h
  constructor
  · simpa [rotate] using hw
  · cases b <;> simpa [ins] using hu
  · cases b <;> simpa [base] using hv

theorem Same.extract_back (h : Same (l++[(b,x)]) m)
    (hd : Apart (ins (l++[(b,x)])) (base (l++[(b,x)]))) :
    ∃ a c, m = a ++ (b,x)::c ∧ Same l (a++c) := by
  have hr : Same ((b,x)::l.reverse) m.reverse := by simpa using h.reverse
  have ht : Apart (ins ((b,x)::l.reverse)) (base ((b,x)::l.reverse)) := by
    cases b <;> simpa [ins,base] using hd.reverse
  obtain ⟨a,c,he,ha⟩ := hr.extract_front ht
  exact ⟨c.reverse,a.reverse,by simpa using congrArg List.reverse he,by simpa using ha.reverse⟩

theorem slide_transfer (h : Same (l++(b,x)::(!b,y)::r) m)
    (hd : Apart (ins (l++(b,x)::(!b,y)::r)) (base (l++(b,x)::(!b,y)::r))) :
    ∃ n, Same (l++(!b,y)::(b,x)::r) n ∧ starts false n ≤ starts false m + 1 := by
  by_cases hxy : x = y
  · subst y
    refine ⟨m,?_,by omega⟩
    obtain ⟨hw,hu,hv⟩ := h
    constructor
    · simpa using hw
    · cases b <;> simpa [ins] using hu
    · cases b <;> simpa [base] using hv
  have h' : Same ((l++[(b,x)])++(!b,y)::r) m := by simpa using h
  have hd' : Apart (ins ((l++[(b,x)])++(!b,y)::r))
      (base ((l++[(b,x)])++(!b,y)::r)) := by simpa using hd
  obtain ⟨s,t,rfl,hs,ht⟩ := h'.split hd' (by simp) rfl hxy
  have hd'' : Apart (ins (l++[(b,x)]) ++ ins ((!b,y)::r))
      (base (l++[(b,x)]) ++ base ((!b,y)::r)) := by cases b <;> simpa [ins,base] using hd'
  obtain ⟨a,c,rfl,ha⟩ := hs.extract_back hd''.initial
  obtain ⟨d,e,rfl,he⟩ := ht.extract_front hd''.suffix
  refine ⟨(a++c)++(!b,y)::(b,x)::(d++e),?_,?_⟩
  · obtain ⟨ha₀,ha₁,ha₂⟩ := ha
    obtain ⟨he₀,he₁,he₂⟩ := he
    constructor
    · simp [ha₀,he₀]
    · simp [ins] at ha₁ he₁
      simp [ins,ha₁,he₁]
    · simp [base] at ha₂ he₂
      simp [base,ha₂,he₂]
  · have h₁ := starts_deletion false a (c++(d++(!b,y)::e)) (b,x)
    have h₂ := starts_deletion false (a++c++d) e (!b,y)
    have h₃ := starts_pair false b (a++c) (d++e) x y
    simp only [List.append_assoc,List.cons_append] at h₁ h₂ h₃ ⊢
    omega

end Hughes.Gap
