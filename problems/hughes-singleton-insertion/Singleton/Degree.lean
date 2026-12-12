import Singleton.Vectors

/-!
# Complete degree formula and the ABA diagnostic
-/

namespace Hughes

variable {α : Type} {T a b c : List α} {h j k l : Nat}

theorem Family.degree (F : Family T a b c h j k l) (L R : List α) :
    Exact (if T.length ≤ b.length then 1
      else if h < k ∧ j ≤ k ∧ j < l ∧ h ≤ l then 3 else 2)
      (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  by_cases hb : T.length ≤ b.length
  · rw [if_pos hb]
    exact exact_one (F.long_one L R hb)
  rw [if_neg hb]
  by_cases hc : h < k ∧ j ≤ k ∧ j < l ∧ h ≤ l
  · rw [if_pos hc]
    exact (F.criterion_iff L R).mpr ⟨by omega,hc⟩
  rw [if_neg hc]
  apply exact_two
  · apply Classical.byContradiction
    intro hn
    have hw := (exact_three (Family.three_run T a b c L R k l)).mpr hn
    exact hc (F.necessary L R hw).2
  · have m := F.pattern (by omega)
    apply m.swapped_no_one m rfl
    simp only [core,baseWord,List.length_append]
    omega

theorem primitive_ABA {A B : α} (hne : A ≠ B) : Primitive [A,B,A] := by
  refine ⟨by simp,?_⟩
  intro z n he
  have hh := congrArg List.length he
  rw [copies_len] at hh
  change 3 = n*z.length at hh
  apply Classical.byContradiction
  intro hn
  cases z with
  | nil => simp at hh
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.length_cons,List.length_nil,Nat.mul_one] at hh
      rw [show n = 3 by omega] at he
      simp only [copies,List.singleton_append,List.cons.injEq] at he
      exact hne (he.1.trans he.2.1.symm)
    | cons y ys =>
      have := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ (x::y::ys).length by simp)
      omega

/-- The four comparisons printed after Theorem 9 of Ma, Zhang and Hughes.
The original diagnostic has empty L, R. -/
theorem ABA_criterion {A B : α} (hne : A ≠ B) (L R : List α)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    let T := [A,B,A]
    let a := copies T (h-1) ++ [A,B]
    let c := [B,A] ++ copies T (j-1)
    Exact 3 (a++[A]++c) (L++baseWord T k l++R) (L++core T a [A] c k l++R)
      ↔ h < k ∧ j ≤ k ∧ j < l ∧ h ≤ l := by
  intro T a c
  have F : Family T a [A] c h j k l := by
    refine ⟨primitive_ABA hne,⟨by simp [a],by simp,by simp [c],hk,hl⟩,?_,?_⟩
    · unfold a
      rw [List.append_assoc]
      exact (copies_right T hh).symm
    · exact (copies_left T hj).symm
  simpa only [Criterion,show [A].length < T.length by simp [T], true_and] using F.criterion_iff L R

end Hughes
