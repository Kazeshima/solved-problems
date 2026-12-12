import StateMaximum.RankBox
import StateMaximum.FloorProduct

/-! A finite formulation of the volume lower bound in Section 24.
The bound assumes only an actual filled run on each specified holder
set, with a bound on the weighted loss measured at a subhistory. -/

open Finset StateMaximum
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n b m t : ℕ} (I : Market n) {X Y : History n} {W H : Finset (Agent n)}

variable {I}

theorem Filled.grid_lower (hx : I.Filled b H W X) (hw : I.Initial W)
    (hy : Y ⊆ X) (hm : b + m ≤ W.card)
    (ht : ∑ p ∈ univ \ H, I.loss b m Y p ≤ t) :
    let B := (n-W.card) * (W.card-(b+m)) + t
    b^B * W.card^(n-W.card) ≤
      (b+1)^B * (∏ p ∈ univ \ H, (I.ranked b).trials (insert p H) p) := by
  let B := (n-W.card) * (W.card-(b+m)) + t
  let c := I.allowance b m Y
  obtain ⟨μ,hμ⟩ := hx.allowance_safe hw hy hm
  have hc : (univ \ H).card = n - W.card := by
    rw [card_sdiff (subset_univ _),hx.size]
    simp
  have ha : ∀ p ∈ univ \ H, b ≤ c p := fun p _ => Nat.le_add_right _ _
  have hb : ∑ p ∈ univ \ H, (W.card - c p) ≤ B := by
    calc
      _ ≤ ∑ p ∈ univ \ H, (W.card-(b+m) + I.loss b m Y p) := by
        apply sum_le_sum
        intro p _
        unfold c allowance
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,hc,nsmul_eq_mul]
        exact Nat.add_le_add_left ht _
  have hu := floor_product (univ \ H) c b W.card B ha hb
  rw [hc] at hu
  refine hu.trans (Nat.mul_le_mul_left _ ?_)
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  exact (hμ.dimensions p (mem_sdiff.mp hp).2).le

variable (I)

theorem ranked_lower (F : Finset (Finset (Agent n))) (hw : I.Initial W)
    (hm : b + m ≤ W.card)
    (good : ∀ H ∈ F, ∃ X Y, I.Filled b H W X ∧ Y ⊆ X ∧
        ∑ p ∈ univ \ H, I.loss b m Y p ≤ t) :
    let B := (n-W.card) * (W.card-(b+m)) + t
    F.card * (b^B * W.card^(n-W.card)) ≤ (b+1)^B * (I.ranked b).states.card := by
  let B := (n-W.card) * (W.card-(b+m)) + t
  have sub : F ⊆ (univ : Finset (Agent n)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [(I.ranked b).count_formula]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))
  rw [mul_sum]
  have hc : F.card * (b^B * W.card^(n-W.card)) =
      ∑ _H ∈ F, b^B * W.card^(n-W.card) := by simp
  rw [hc]
  apply sum_le_sum
  intro H hh
  obtain ⟨X,Y,hx,hy,ht⟩ := good H hh
  exact hx.grid_lower hw hy hm ht

end StableMatching.Market
