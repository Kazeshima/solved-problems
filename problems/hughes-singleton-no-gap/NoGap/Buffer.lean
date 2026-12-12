import NoGap.Apart

/-!
# Comparing suffixes of two masks

For the same suffix of the output, one mask may have extra letters of
the inserted source and the other extra letters of the base. Under
Apart these two extra words are powers of the same letter. Moreover
each extra source is used in the initial constant run of the suffix.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {m n : Mask α} {a b : List α}

theorem run_cancel_last {k : Nat} (h : a++[x] = run y (k+1)) :
    x = y ∧ a = run y k := by
  rw [run_end] at h
  have he := congrArg List.reverse h
  simp at he
  rw [he.1] at h
  exact ⟨he.1,List.append_cancel_right h⟩

set_option maxHeartbeats 800000 in
theorem buffer (hw : showWord m = showWord n)
    (hu : ins m = a ++ ins n) (hv : base n = b ++ base m)
    (hd : Apart (ins m) (base n)) :
    (a = [] ∧ b = []) ∨
    ∃ x k, a = run x (k+1) ∧ b = run x (k+1) ∧ Early true x m ∧ Early false x n := by
  induction m generalizing n a b with
  | nil =>
    cases n with
    | nil => simp [ins,base] at *; exact Or.inl ⟨hu,hv⟩
    | cons h n => simp at hw
  | cons h m ih =>
    cases n with
    | nil => simp at hw
    | cons g n =>
      obtain ⟨i,x⟩ := h
      obtain ⟨j,y⟩ := g
      change x::showWord m = y::showWord n at hw
      obtain ⟨rfl,hh⟩ := List.cons.inj hw
      have hl : a.length = b.length := by
        have h₁ := mask_size ((i,x)::m)
        have h₂ := mask_size ((j,x)::n)
        have h₃ := congrArg List.length hh
        rw [hu,List.length_append,List.length_cons] at h₁
        rw [hv,List.length_append,List.length_cons] at h₂
        simp at h₃
        omega
      cases a with
      | nil => exact Or.inl ⟨rfl,List.length_eq_zero_iff.mp hl.symm⟩
      | cons s a =>
        cases b with
        | nil => simp at hl
        | cons t b =>
          right
          cases i <;> cases j
          · -- both masks consume a base letter
            change x::base n = t::(b++x::base m) at hv
            obtain ⟨rfl,hb⟩ := List.cons.inj hv
            have hd' : Apart (ins m) (base n) :=
              (show Apart ([]++ins m) ([x]++base n) from hd).suffix
            rcases ih hh (a:=s::a) (b:=b++[x]) hu (by simpa using hb) hd' with
              h|⟨z,k,h₁,h₂,hm,_⟩
            · simp at h
            obtain ⟨rfl,hb'⟩ := run_cancel_last h₂
            exact ⟨x,k,h₁,by rw [hb',run_succ],hm.delay,early_now _ _ _⟩
          · -- both extra words acquire x at the right
            have hu' : ins m = ((s::a)++[x])++ins n := by
              simpa [ins] using hu
            have hv' : base n = ((t::b)++[x])++base m := by
              simpa [base] using hv
            rcases ih hh hu' hv' hd with h|⟨z,k,h₁,h₂,hm,hn⟩
            · simp at h
            obtain ⟨rfl,_⟩ := run_cancel_last h₁
            cases k with
            | zero => simp at h₁
            | succ k =>
              exact ⟨x,k,(run_cancel_last h₁).2,(run_cancel_last h₂).2,hm.delay,hn.delay⟩
          · -- the two extra words lose their first letter
            change x::ins m = s::(a++ins n) at hu
            change x::base n = t::(b++base m) at hv
            obtain ⟨rfl,ha⟩ := List.cons.inj hu
            obtain ⟨rfl,hb⟩ := List.cons.inj hv
            have ht := (show Apart (x::ins m) (x::base n) from hd).tail
            rcases ih hh ha hb ht with ⟨rfl,rfl⟩|⟨z,k,rfl,rfl,_,_⟩
            · exact ⟨x,0,rfl,rfl,early_now _ _ _,early_now _ _ _⟩
            · change Apart (x::ins m) (x::base n) at hd
              rw [ha,hb,run_succ,List.cons_append,List.cons_append] at hd
              obtain rfl := hd.start
              exact ⟨x,k+1,(run_succ _ _).symm,(run_succ _ _).symm,
                early_now _ _ _,early_now _ _ _⟩
          · -- both masks consume an inserted letter
            change x::ins m = s::(a++x::ins n) at hu
            obtain ⟨rfl,ha⟩ := List.cons.inj hu
            have hd' : Apart (ins m) (base n) :=
              (show Apart ([x]++ins m) ([]++base n) from hd).suffix
            rcases ih hh (a:=a++[x]) (b:=t::b) (by simpa using ha) hv hd' with
              h|⟨z,k,h₁,h₂,_,hn⟩
            · simp at h
            obtain ⟨rfl,ha'⟩ := run_cancel_last h₁
            exact ⟨x,k,by rw [ha',run_succ],h₂,early_now _ _ _,hn.delay⟩

end Hughes.Gap
