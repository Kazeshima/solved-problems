import LastEntry.RecordValues

/-! Only the final letter of a low prefix can be a positive record. -/

namespace LastEntry
open PoweredCatalan Finset

variable {c : ℕ} {u p s : Word}

theorem values_last (hc : c ≤ 1) (ha : Above c s) (u : Word) :
    positive (u ++ c::s) = marked c ∪ positive s := by
  induction u with
  | nil =>
    rw [List.nil_append,positive,values,marked]
    split_ifs with h g
    · rw [g]
    · omega
    · exact False.elim (h ⟨by omega,ha⟩)
    · rfl
  | cons a u ih =>
    unfold positive at ih ⊢
    rw [List.cons_append,values,if_neg,empty_union,ih]
    rintro ⟨hl,hh⟩
    have := hh c (List.mem_append_right _ (.head _))
    omega

theorem suffix_values (hn : p ≠ []) (hc : p.getLastD 0 ≤ 1)
    (ha : Above (p.getLastD 0) s) :
    positive (p++s) = marked (p.getLastD 0) ∪ positive s := by
  induction p using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u c _ =>
    rw [List.getLastD_concat] at hc ha ⊢
    rw [List.append_assoc,List.singleton_append,values_last hc ha]

theorem raised_positive (ha : Above 0 s) :
    positive (raised s) = (positive s).image Nat.succ := by
  have hh : down (raised s) = s := by
    simp only [down,raised,List.map_map]
    exact List.map_id _
  have ht : mask (raised s) = [] := by
    apply (mask_nil _).mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Nat.succ_lt_succ (ha j hj)
  rw [values_one,← values_down,hh,ht]
  simp [marked]

end LastEntry
