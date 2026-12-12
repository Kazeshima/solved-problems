import PoweredCatalan.Maximal

/-! A flag is visible directly in an inversion sequence. It marks
a value occurring only once and smaller than every later entry. -/

namespace PoweredCatalan
open Op
variable {x a b i r d : ℕ} {u w : Word} {o : Op}

def Active (a : ℕ) (w : Word) : Prop :=
  a ∈ w ∧ ∀ b ≤ a, ¬ [a,b].Sublist w

@[simp] theorem active_nil : ¬ Active a [] := fun h => List.not_mem_nil h.1

theorem active_cons (h : x ≠ a) : Active a (x::w) ↔ Active a w := by
  constructor
  · intro g
    exact ⟨(List.mem_cons.mp g.1).resolve_left (Ne.symm h),
      fun b hb hs => g.2 b hb (.cons _ hs)⟩
  · intro g
    refine ⟨.tail _ g.1,?_⟩
    intro b hb he
    rcases List.sublist_cons_iff.mp he with e|⟨_,e,_⟩
    · exact g.2 b hb e
    · exact h (List.cons.inj e).1.symm

theorem active_self : Active a (a::w) ↔ ∀ b ∈ w, a < b := by
  constructor
  · intro h b hb
    by_contra hn
    exact h.2 b (by omega) (.cons₂ _ (List.singleton_sublist.mpr hb))
  · intro g
    refine ⟨.head _,?_⟩
    intro b hb he
    have hh := g b (List.singleton_sublist.mp (List.cons_sublist_cons.mp he))
    omega

theorem active_zero (w : Word) : Active 0 w ↔ w.count 0 = 1 := by
  induction w with
  | nil => simp
  | cons y w ih =>
    cases y with
    | zero =>
      rw [active_self,List.count_cons_self]
      have hh : (∀ b ∈ w, 0 < b) ↔ 0 ∉ w := by
        constructor
        · intro h e; exact (Nat.lt_irrefl _) (h _ e)
        · intro h i hi; by_contra hn
          exact h ((show i = 0 by omega) ▸ hi)
      simp [hh,List.count_eq_zero]
    | succ y => simp [active_cons (Nat.succ_ne_zero y),ih]

theorem active_step (w : Word) (ha : 0 < a) :
    Active (a+1) w ↔ Active a (down w) := by
  induction w with
  | nil => simp [down]
  | cons y w ih =>
    change Active (a+1) (y::w) ↔ Active a (y.pred::down w)
    have hh : y = a+1 ↔ y.pred = a := by rw [Nat.pred_eq_sub_one]; omega
    by_cases he : y = a+1
    · rw [hh.mp he,he,active_self,active_self]
      simp only [down,List.mem_map,forall_exists_index,and_imp,
        forall_apply_eq_imp_iff₂,Nat.pred_eq_sub_one]
      constructor
      · intro h b hb
        have hu := h b hb
        omega
      · intro h b hb
        have hu := h b hb
        omega
    · rw [active_cons he,active_cons (mt hh.mpr he),ih]

theorem active_mask (w : Word) : Active 1 w ↔ Active 1 (mask w) := by
  constructor
  · intro h
    exact ⟨mem_mask_one.mpr h.1,fun b hb g => h.2 b hb (g.trans List.filter_sublist)⟩
  · intro h
    refine ⟨mem_mask_one.mp h.1,?_⟩
    intro b hb g
    apply h.2 b hb
    simpa [mask,hb] using (g.filter fun y => decide (y ≤ 1))

theorem active_prefix (n : ℕ) (s : Word) :
    Active 1 (digits n 0 ++ s) ↔ Active 1 s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits_next,List.cons_append,active_cons (by decide : 0 ≠ 1)]
    exact ih

theorem active_stencil (k : ℕ) (o : Op) : Active 1 (stencil k o) ↔ flag o := by
  cases o with
  | leaf => simp [Active,stencil,digits,flag]
  | join i b r =>
    rw [stencil,active_prefix,active_self]
    cases i <;> cases b <;> simp [flag]

end PoweredCatalan
