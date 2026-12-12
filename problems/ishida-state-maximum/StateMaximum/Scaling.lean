import StateMaximum.Colours
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
Numerical estimates for the upper count. The scaling integer M
absorbs the ratio of successive binomial coefficients above h.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum
variable {n h j M : ℕ}

theorem scaled_choose (hm : n ≤ M*h) (hj : h ≤ j) (hn : j ≤ n) :
    n.choose j * M^(n-(j-h)) ≤ n.choose h * M^n := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep : n.choose (j+1) ≤ n.choose j * M := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq, mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (hm.trans
        (Nat.mul_le_mul_left M (by omega))))
    calc
      _ ≤ n.choose j * M * M^(n-(j+1-h)) := Nat.mul_le_mul_right _ hstep
      _ = n.choose j * M^(n-(j-h)) := by
        rw [mul_assoc, ← pow_succ',show n-(j+1-h)+1 = n-(j-h) by omega]
      _ ≤ _ := ih (by omega)

theorem weighted_layers {α : Type} [Fintype α] [DecidableEq α]
    (hc : Fintype.card α = n) (hm : n ≤ M*h) :
    (∑ S ∈ (univ : Finset α).powerset,
        (if h ≤ S.card then M^(n-(S.card-h)) else 0)) ≤
      (n+1)*(n.choose h * M^n) := by
  rw [sum_powerset,card_univ,hc]
  calc
    _ ≤ ∑ _j ∈ range (n+1), n.choose h * M^n := by
      apply sum_le_sum
      intro j hj
      have hjn := mem_range.mp hj
      calc
        _ = ∑ _S ∈ powersetCard j (univ : Finset α),
              (if h ≤ j then M^(n-(j-h)) else 0) := by
          apply sum_congr rfl
          intro S hs
          rw [(mem_powersetCard.mp hs).2]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hc]
          split
          · rename_i hle
            exact scaled_choose hm hle (by omega)
          · simp
    _ = _ := by simp

end StateMaximum
