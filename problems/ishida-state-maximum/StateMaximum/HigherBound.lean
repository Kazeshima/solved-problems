import StateMaximum.Factorial
import StateMaximum.Moment
import Mathlib.Data.Nat.Choose.Sum

/-!
Applying the full family of moment inequalities to each layer.
The eight-row upper bound is unconditional. The paper improves it
by combining layer bounds with restrictions to seven rows.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching
def layerEnvelope (n h : ℕ) :=
  ∑ j ∈ range (n-h+1), n.choose (h+j) * h^(n-h-j)

def momentEnvelope (n : ℕ) := ∑ h ∈ range (n+1), layerEnvelope n h

namespace Market
variable {n h : ℕ} (I : Market n) {H : Finset (Agent n)}

private theorem binomial_product (hh : H.card = h) :
    (∏ p ∈ univ \ H, I.trials (insert p H) p) ≤
      ∑ j ∈ range (n-h+1), (I.exceptional H).card.choose j * h^(n-h-j) := by
  let A := I.exceptional H
  let B := (univ \ H) \ A
  have hA : A ⊆ univ \ H := filter_subset _ _
  have hab : A.card + B.card = n-h := by
    rw [add_comm,card_sdiff_add_card_eq_card hA,card_sdiff (subset_univ _),hh]
    simp
  refine le_trans (I.exceptional_product hh) ?_
  calc
    (h+1)^A.card * h^B.card =
        ∑ j ∈ range (A.card+1), A.card.choose j * h^(n-h-j) := by
      rw [add_comm h 1,add_pow,sum_mul]
      apply sum_congr rfl
      intro j hj
      have hle := mem_range.mp hj
      have he : n-h-j = A.card-j+B.card := by omega
      rw [he,pow_add,one_pow,one_mul,Nat.cast_id]
      ac_rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _

/-- All factorial moments together bound the number of histories
with exactly h occupied receivers. -/
theorem occupancy_factorial (h : ℕ) :
    (I.occupancy h).card ≤ layerEnvelope n h := by
  rw [I.occupancy_formula]
  let S := powersetCard h (univ : Finset (Agent n))
  calc
    _ ≤ ∑ H ∈ S, ∑ j ∈ range (n-h+1),
        (I.exceptional H).card.choose j * h^(n-h-j) := by
      exact sum_le_sum fun H hh => I.binomial_product (mem_powersetCard.mp hh).2
    _ ≤ _ := by
      rw [sum_comm]
      unfold layerEnvelope
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (I.exceptional_moments h j)

theorem moment_upper : I.states.card ≤ momentEnvelope n := by
  rw [I.occupancy_sum,momentEnvelope]
  exact sum_le_sum fun h _ => I.occupancy_factorial h

set_option maxHeartbeats 0 in
theorem eight_upper (J : Market 8) : J.states.card ≤ 57445 := by
  refine le_trans J.moment_upper ?_
  decide +kernel

end Market
end StableMatching
