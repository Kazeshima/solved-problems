import StateMaximum.Counting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
The unrestricted upper bound from the grid dimensions. Decompose
the count into layers by the number of occupied receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching

def envelope (n : ℕ) : ℕ :=
  ∑ h ∈ range (n+1), n.choose h * (h+1)^(n-h)

namespace Market
variable {n h : ℕ} (I : Market n) {H S : Finset (Agent n)}

def occupancy (h : ℕ) : Finset (History n) :=
  I.states.filter (fun X => (I.holders X).card = h)

theorem occupancy_formula (h : ℕ) :
    (I.occupancy h).card =
      ∑ H ∈ powersetCard h univ, ∏ p ∈ univ \ H, I.trials (insert p H) p := by
  have maps : Set.MapsTo I.holders (↑(I.occupancy h)) (↑(powersetCard h (univ : Finset (Agent n)))) :=
    fun _ hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro H hh
  rw [← I.holders_formula]
  congr 1
  ext X
  rw [occupancy,mem_filter,mem_filter,mem_filter]
  constructor
  · exact fun ⟨⟨hs,_⟩,he⟩ => ⟨hs,he⟩
  · rintro ⟨hs,he⟩
    exact ⟨⟨hs,by rw [he,(mem_powersetCard.mp hh).2]⟩,he⟩

theorem occupancy_sum :
    I.states.card = ∑ h ∈ range (n+1), (I.occupancy h).card := by
  rw [I.count_formula,sum_powerset]
  have hc : (univ : Finset (Agent n)).card = n := by simp
  rw [hc]
  exact sum_congr rfl fun h _ => (I.occupancy_formula h).symm

theorem holders_upper (H : Finset (Agent n)) :
    (I.states.filter (fun X => I.holders X = H)).card ≤ (H.card+1)^(n-H.card) := by
  rw [I.holders_formula]
  calc
    _ ≤ ∏ _p ∈ univ \ H, (H.card+1) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have h := I.trials_le (insert p H) p
      rwa [card_insert_of_not_mem (mem_sdiff.mp hp).2] at h
    _ = _ := by rw [prod_const,card_sdiff (subset_univ _)]; simp

theorem occupancy_upper (h : ℕ) :
    (I.occupancy h).card ≤ n.choose h * (h+1)^(n-h) := by
  rw [I.occupancy_formula]
  calc
    _ ≤ ∑ _H ∈ powersetCard h (univ : Finset (Agent n)), (h+1)^(n-h) := by
      apply sum_le_sum
      intro H hh
      have he := I.holders_upper H
      rwa [I.holders_formula,(mem_powersetCard.mp hh).2] at he
    _ = _ := by simp [card_powersetCard]

theorem state_upper : I.states.card ≤ envelope n := by
  rw [I.occupancy_sum,envelope]
  exact sum_le_sum fun h _ => I.occupancy_upper h

end Market
end StableMatching
