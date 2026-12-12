import LastEntry.Raised

/-! Positive strict right-to-left minimum values. Shifting down deletes
a possible record one and subtracts one from all remaining records. -/

namespace LastEntry
open PoweredCatalan Finset

def values (t : ℕ) : Word → Finset ℕ
  | [] => ∅
  | a::w => (if t ≤ a ∧ ∀ i ∈ w, a < i then {a} else ∅) ∪ values t w

abbrev positive := values 1

def marked (c : ℕ) : Finset ℕ := if c = 1 then {1} else ∅

def update (r : Finset ℕ) (c : ℕ) := marked c ∪ r.image Nat.succ

variable {x c : ℕ} {u w p s : Word}

theorem values_one (w : Word) :
    positive w = marked ((mask w).getLastD 0) ∪ values 2 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    match a with
    | 0 =>
      rw [show mask (0::w) = 0::mask w by simp [mask],List.getLastD_cons]
      simp only [positive,values,show ¬ 1 ≤ 0 by decide,show ¬ 2 ≤ 0 by decide,false_and,
        if_false,empty_union]
      exact ih
    | 1 =>
      rw [show mask (1::w) = 1::mask w by simp [mask],List.getLastD_cons]
      by_cases h : mask w = []
      · have hh := (mask_nil w).mp h
        have hg : (1 ≤ 1 ∧ ∀ i ∈ w, 1 < i) := ⟨le_rfl,hh⟩
        simp only [positive,values,if_pos hg,show ¬ 2 ≤ 1 by decide,false_and,
          if_false,empty_union,h]
        simp [positive,h,marked] at ih
        simp [ih,marked]
      · have he : ¬ (1 ≤ 1 ∧ ∀ i ∈ w, 1 < i) :=
          fun g => h ((mask_nil w).mpr g.2)
        rw [last_default h 1 0]
        simp only [positive,values,if_neg he,show ¬ 2 ≤ 1 by decide,false_and,
          if_false,empty_union]
        exact ih
    | a+2 =>
      rw [show mask ((a+2)::w) = mask w by simp [mask]]
      unfold positive at ih ⊢
      rw [values,values,ih]
      simp only [show 1 ≤ a+2 by omega,show 2 ≤ a+2 by omega,true_and]
      exact union_left_comm _ _ _

theorem values_down (w : Word) :
    (positive (down w)).image Nat.succ = values 2 w := by
  induction w with
  | nil => simp [down,positive,values]
  | cons a w ih =>
    have hh : (1 ≤ a.pred ∧ ∀ i ∈ down w, a.pred < i) ↔
        (2 ≤ a ∧ ∀ i ∈ w, a < i) := by
      simp only [down,List.mem_map,forall_exists_index,and_imp,
        forall_apply_eq_imp_iff₂,Nat.pred_eq_sub_one]
      constructor
      · rintro ⟨hp,h⟩
        refine ⟨by omega,?_⟩
        intro z hz
        have hh := h z hz
        omega
      · rintro ⟨hp,h⟩
        refine ⟨by omega,?_⟩
        intro z hz
        have hh := h z hz
        omega
    change (values 1 (a.pred::down w)).image Nat.succ = _
    unfold positive at ih
    rw [values,values,image_union,ih]
    simp only [hh]
    split
    · rename_i h
      rw [image_singleton,show a.pred.succ = a by rw [Nat.pred_eq_sub_one]; omega]
    · simp

theorem values_update (w : Word) :
    positive (0::w) = update (positive (down w)) ((mask w).getLastD 0) := by
  have he : positive (0::w) = positive w := by simp [positive,values]
  rw [he,values_one w,update,values_down]

theorem unroll_values {v : Trace} {o : Op}
    (hs : Walk 1 v) (ho : Fits (width 1 v) o) (x : ℕ) :
    positive (unroll ((x,o)::v)) = update (positive (unroll v)) (tick o) := by
  obtain ⟨hd,hm⟩ := unpack hs ho
  change positive (0::suffix v o) = _
  rw [values_update,hd,hm,stencil_last]

end LastEntry
