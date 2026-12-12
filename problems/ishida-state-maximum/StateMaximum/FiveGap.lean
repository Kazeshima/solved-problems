import StateMaximum.Weighted

/-!
Numerical comparison behind the five-row tail theorem. Four strict
two-proposer losses, each with multiplicity at least eight times the
full-set weight, cost more than the possible increase from 203 to 232.
The finite upper estimates and the existence of the four losses are
explicit inputs, proved in the paper.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum

def bellTail : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 15
  | 4 => 52
  | 5 => 203
  | _ => 0

theorem crossing_gap {α : Type} [DecidableEq α] (E : Finset α)
    (w q : Finset α → ℕ) (X : Finset (Finset α))
    (size : E.card = 5) (pos : 0 < w E)
    (small : ∀ S ∈ E.powerset.erase E, q S ≤ bellTail S.card)
    (large : q E ≤ 232)
    (cross : ∀ S ∈ X, S ⊆ E ∧ S.card = 2 ∧ q S ≤ 4 ∧ 8*w E ≤ w S)
    (count : 4 ≤ X.card) :
    (∑ S ∈ E.powerset, w S * q S) < ∑ S ∈ E.powerset, w S * bellTail S.card := by
  let T := E.powerset.erase E
  have hx : X ⊆ T := by
    intro S hs
    obtain ⟨sub,hs',_⟩ := cross S hs
    exact mem_erase.mpr ⟨(fun h => by rw [h,size] at hs'; contradiction),mem_powerset.mpr sub⟩
  have h1 : (∑ S ∈ T, w S*q S) + 32*w E ≤ ∑ S ∈ T, w S*bellTail S.card := by
    have hl : 32*w E ≤ ∑ S ∈ T, (if S ∈ X then 8*w E else 0) := by
      have hf : T.filter (fun S => S ∈ X) = X := by
        ext S
        rw [mem_filter]
        exact ⟨And.right,fun h => ⟨hx h,h⟩⟩
      rw [← sum_filter,hf,sum_const,nsmul_eq_mul]
      have hc := Nat.mul_le_mul_right (8*w E) count
      rw [← Nat.mul_assoc] at hc
      exact hc
    apply le_trans (Nat.add_le_add_left hl _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S hs
    by_cases h : S ∈ X
    · obtain ⟨_,hs',hv,hm⟩ := cross S h
      rw [if_pos h,hs',show bellTail 2 = 5 by rfl]
      have hq := Nat.mul_le_mul_left (w S) hv
      omega
    · rw [if_neg h,Nat.add_zero]
      exact Nat.mul_le_mul_left _ (small S hs)
  have he : E ∈ E.powerset := mem_powerset.mpr (Subset.refl _)
  rw [← add_sum_erase _ _ he,← add_sum_erase _ (fun S => w S * bellTail S.card) he]
  change w E * q E + (∑ S ∈ T, w S*q S) <
    w E * bellTail E.card + ∑ S ∈ T, w S*bellTail S.card
  rw [size,show bellTail 5 = 203 by rfl]
  have hq := Nat.mul_le_mul_left (w E) large
  omega

end StateMaximum
