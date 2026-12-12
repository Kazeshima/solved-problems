import NoGap.Mask

/-!
# Comparing slot count and mask cost

The auxiliary statement with an open inserted run allows a direct
induction on a mask. Conversely every slot adds at most one start.
-/

namespace Hughes.Gap
variable {α : Type} {u v w : List α} {k : Nat}

theorem cons_base (h : Insert k u v w) (x : α) : Insert k u (x::v) (x::w) := by
  cases h with
  | zero => exact Insert.zero _
  | step a b rest => exact Insert.step (x::a) b rest

private theorem slot_count (m : Mask α) :
    Insert (starts false m) (ins m) (base m) (showWord m) ∧
    ∀ a, Insert (starts true m + 1) (a++ins m) (base m) (a++showWord m) := by
  induction m with
  | nil =>
    exact ⟨Insert.zero _,fun a => Insert.step [] a (Insert.zero [])⟩
  | cons h m ih =>
    obtain ⟨b,x⟩ := h
    cases b
    · have hp := cons_base ih.1 x
      simp only [starts,toll,Bool.false_eq_true,not_true_eq_false, and_false,if_false,Nat.zero_add]
      exact ⟨hp,fun a => Insert.step [] a hp⟩
    · refine ⟨?_,fun a => ?_⟩
      · simpa [ins,base,starts,toll,Nat.add_comm] using ih.2 [x]
      · simpa [ins,base,starts,toll] using ih.2 (a++[x])

theorem mask_insert (m : Mask α) :
    Insert (starts false m) (ins m) (base m) (showWord m) :=
  (slot_count m).1

private theorem starts_base (m : Mask α) (a : List α) :
    starts false (ink false a++m) = starts false m := by
  induction a <;> simp [starts,toll, *]

private theorem starts_ins (m : Mask α) (a : List α) (b : Bool) :
    starts b (ink true a++m) ≤ starts false m + toll b true := by
  induction a generalizing b with
  | nil =>
    cases m with
    | nil => simp [starts]
    | cons h m =>
      obtain ⟨c,x⟩ := h
      cases c <;> cases b <;> simp [starts,toll] <;> omega
  | cons x a ih =>
    have hh := ih true
    simp [toll] at hh
    simp only [ink_cons,List.cons_append,starts]
    omega

theorem insert_mask (h : Insert k u v w) :
    ∃ m : Mask α, ins m = u ∧ base m = v ∧ showWord m = w ∧ starts false m ≤ k := by
  induction h with
  | zero v =>
    refine ⟨ink false v,by simp [ins],by simp [base],by simp,?_⟩
    simpa [starts] using Nat.le_of_eq (starts_base ([] : Mask α) v)
  | step a b _ ih =>
    obtain ⟨m,rfl,rfl,rfl,hm⟩ := ih
    refine ⟨ink false a++(ink true b++m),by simp [ins],by simp [base],by simp,?_⟩
    rw [starts_base]
    have hh := starts_ins m b false
    simp [toll] at hh
    omega

end Hughes.Gap
