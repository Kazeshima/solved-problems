import PoweredCatalan.Peel
import PoweredCatalan.Statistics

/-! Legal binary choices among the old zero positions. -/

namespace PoweredCatalan
open Op

def digits (n d : ℕ) := List.replicate n d

def stencil (k : ℕ) : Op → Word
  | leaf => digits k 0
  | join i b r => digits r 0 ++ 1 :: (digits i 0 ++ digits b 1)

variable {w s t : Word} {k i b r x : ℕ} {o : Op}

@[simp] theorem digits_zero : digits 0 x = [] := rfl
@[simp] theorem digits_next : digits (k+1) x = x :: digits k x := List.replicate_succ
@[simp] theorem digits_len : (digits k x).length = k := List.length_replicate

theorem Binary.break_one (hw : Binary w) :
    w = digits w.length 0 ∨ ∃ r s, w = digits r 0 ++ 1::s ∧ Binary s := by
  induction w with
  | nil => exact .inl rfl
  | cons y w ih =>
    have hy := hw _ (.head _)
    have ht : Binary w := fun i hi => hw i (.tail _ hi)
    by_cases hz : y = 0
    · subst y
      rcases ih ht with h|⟨r,s,h,hs⟩
      · left; rw [List.length_cons,digits_next]; exact congrArg (0::·) h
      · right; exact ⟨r+1,s,by rw [digits_next,List.cons_append,h],hs⟩
    · have h : y = 1 := by omega
      exact .inr ⟨0,w,by rw [h]; rfl,ht⟩

theorem Binary.ones (hw : Binary w) (hz : 0 ∉ w) : w = digits w.length 1 := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    obtain ⟨hn,hh⟩ : 0 ≠ y ∧ 0 ∉ w := by simpa using hz
    have hu := hw _ (.head _)
    rw [List.length_cons,digits_next,show y = 1 by omega]
    exact congrArg (1::·) (ih (fun i hi => hw i (.tail _ hi)) hh)

theorem skip_zeros (n : ℕ) : (1::s).Sublist (digits n 0 ++ w) ↔ (1::s).Sublist w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits_next,List.cons_append,List.sublist_cons_iff]
    simp [ih]

theorem Binary.ordered (hw : Binary w) (hn : ¬ [1,0].Sublist w) :
    ∃ i b, w = digits i 0 ++ digits b 1 := by
  rcases hw.break_one with h|⟨r,s,rfl,hs⟩
  · exact ⟨w.length,0,by rw [digits_zero,List.append_nil]; exact h⟩
  · have hh : 0 ∉ s := fun h =>
      hn ((skip_zeros r).mpr (.cons₂ 1 (List.singleton_sublist.mpr h)))
    exact ⟨r,s.length+1,by rw [digits_next,← hs.ones hh]⟩

theorem stencil_exists (hw : Binary w) (hn : No110 w) :
    ∃ o, Fits w.length o ∧ stencil w.length o = w := by
  rcases hw.break_one with h|⟨r,s,rfl,hs⟩
  · exact ⟨leaf,trivial,h.symm⟩
  · have hh : ¬ [1,0].Sublist s := fun h =>
      hw.clean.mp hn ((skip_zeros r).mpr (.cons₂ 1 h))
    obtain ⟨i,b,rfl⟩ := hs.ordered hh
    exact ⟨join i b r,by simp [Fits]; omega,rfl⟩

theorem stencil_binary (k : ℕ) (o : Op) : Binary (stencil k o) := by
  intro i hi
  cases o <;> simp [stencil,digits,List.mem_replicate] at hi <;> omega

theorem stencil_legal (k : ℕ) (o : Op) : No110 (stencil k o) := by
  rw [(stencil_binary k o).clean]
  cases o with
  | leaf =>
    intro h
    have hg : 1 ∈ digits k 0 := h.subset (.head _)
    simp [digits] at hg
  | join i b r =>
    rw [stencil,skip_zeros]
    have hn : ¬ [1,0].Sublist (digits i 0 ++ digits b 1) := by
      rw [skip_zeros]
      intro h
      have hh := h.subset (show 0 ∈ [1,0] by simp)
      simp [digits] at hh
    intro h
    rcases List.sublist_cons_iff.mp h with e|⟨t,e,ht⟩
    · exact hn ((List.sublist_cons_self _ _).trans e)
    · obtain ⟨_,rfl⟩ := List.cons.inj e
      exact hn ht

theorem stencil_length (h : Fits k o) : (stencil k o).length = k := by
  cases o <;> simp [stencil,Fits] at *
  omega

theorem zeros_stencil (k : ℕ) (o : Op) :
    (stencil k o).count 0 + 1 = act k o := by
  cases o <;> simp [stencil,digits,act,List.count_replicate,List.count_cons]
  omega

theorem ones_stencil (k : ℕ) (o : Op) :
    1 ∈ stencil k o ↔ o ≠ leaf := by
  cases o <;> simp [stencil,digits]

theorem first_one {m n : ℕ} (h : digits m 0 ++ 1::s = digits n 0 ++ 1::t) :
    m = n ∧ s = t := by
  induction m generalizing n with
  | zero => cases n <;> simp_all
  | succ m ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [digits_next,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := ih h
      trivial

theorem stencil_injective (k : ℕ) : Function.Injective (stencil k) := by
  intro o p he
  have hh : o ≠ leaf ↔ p ≠ leaf := by rw [← ones_stencil k,← ones_stencil k,he]
  have hz := congrArg (List.count 0) he
  have ho := congrArg (List.count 1) he
  cases o <;> cases p
  · rfl
  · simp at hh
  · simp at hh
  · obtain ⟨rfl,ht⟩ := first_one he
    simp [stencil,digits,List.count_replicate,List.count_cons] at hz ho
    congr 1

end PoweredCatalan
