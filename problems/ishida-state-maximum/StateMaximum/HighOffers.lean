import StateMaximum.Allocation

/-!
For a fixed height i, count the first b offers of height at least i.
Every offer one level higher needs one of these offers to have hit
a load of height at least i, provided at most b high offers occurred.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α : Type} [DecidableEq α] (j : ℕ → α) (i b : ℕ)

def offers (T : ℕ) : ℕ :=
  ∑ t ∈ range T, if i ≤ current j t then 1 else 0

def selected (t : ℕ) : Prop := i ≤ current j t ∧ offers j i t < b

def hits (T : ℕ) : ℕ :=
  ∑ t ∈ range T, if selected j i b t ∧ i ≤ ordinary j t (j t) then 1 else 0

theorem offers_next (t : ℕ) :
    offers j i (t+1) = offers j i t + if i ≤ current j t then 1 else 0 := by
  simp only [offers,sum_range_succ]

theorem selected_count (T : ℕ) :
    (∑ t ∈ range T, if selected j i b t then 1 else 0) = min b (offers j i T) := by
  induction T with
  | zero => simp [offers]
  | succ t ih =>
    rw [sum_range_succ,ih,offers_next]
    unfold selected
    split_ifs <;> omega

theorem selected_agree {j' : ℕ → α} {t : ℕ} (h : ∀ s < t, j s = j' s) :
    selected j i b t ↔ selected j' i b t := by
  have he : offers j i t = offers j' i t := by
    refine sum_congr rfl ?_
    intro u hu
    have hu := mem_range.mp hu
    have hf := flow_agree j (j' := j') (t := u) (fun s hs => h s (by omega))
    simp only [current,hf]
  simp only [selected,current,flow_agree j h,he]

/-- Every level-(i+1) offer has a distinct earlier hit. -/
theorem next_level (hi : 0 < i) (T : ℕ) (hb : offers j i T ≤ b) :
    offers j (i+1) T ≤ hits j i b T := by
  cases T with
  | zero => simp [offers]
  | succ t =>
    unfold hits
    rw [sum_range_succ]
    unfold offers
    rw [sum_range_succ',current_zero,if_neg (by omega : ¬ i+1 ≤ 1),add_zero]
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro s hs
    by_cases h : i+1 ≤ current j (s+1)
    · rw [if_pos h]
      have ht := mem_range.mp hs
      rw [current_next,small] at h
      have hc : i ≤ current j s := by omega
      have hu : offers j i (s+1) ≤ offers j i (t+1) := by
        unfold offers
        exact sum_le_sum_of_subset (range_mono (by omega))
      rw [offers_next,if_pos hc] at hu
      have hr : selected j i b s := ⟨hc,by omega⟩
      rw [if_pos (show selected j i b s ∧ i ≤ ordinary j s (j s) from ⟨hr,by omega⟩)]
    · rw [if_neg h]
      exact Nat.zero_le _

variable [Fintype α]

def tall (t : ℕ) := univ.filter (fun r => i ≤ ordinary j t r)

theorem tall_count (hi : 0 < i) (t : ℕ) :
    (tall j i t).card ≤ offers j i t := by
  induction t with
  | zero => simp [tall,offers,not_le_of_gt hi]
  | succ t ih =>
    rw [offers_next]
    by_cases h : i ≤ current j t
    · have hsub : tall j i (t+1) ⊆ insert (j t) (tall j i t) := by
        intro r hr
        rw [mem_insert]
        by_cases he : r = j t
        · exact .inl he
        · have hs := (mem_filter.mp hr).2
          rw [ordinary_next,Function.update_of_ne he] at hs
          exact .inr (mem_filter.mpr ⟨mem_univ _,hs⟩)
      rw [if_pos h]
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ih))
    · have hsub : tall j i (t+1) ⊆ tall j i t := by
        intro r hr
        have hs := (mem_filter.mp hr).2
        rw [ordinary_next] at hs
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases he : r = j t
        · subst r
          rw [Function.update_self] at hs
          omega
        · rwa [Function.update_of_ne he] at hs
      rw [if_neg h,add_zero]
      exact (card_le_card hsub).trans ih

end StateMaximum.Allocation
