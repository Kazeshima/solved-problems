import StateMaximum.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A sharper layer estimate. Apply the arithmetic-geometric mean
inequality to the exceptional and ordinary factors. The two-valued
inequality is proved directly in the natural numbers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n h : ℕ} (I : Market n) {H : Finset (Agent n)}

private theorem binomial_low (h t : ℕ) :
    (h+1+t)*h^t ≤ (h+1)*(h+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ]
    have hm := Nat.mul_le_mul_right (h+1) ih
    have hh := Nat.zero_le ((t+1)*h^t)
    linarith only [hm,hh]

private theorem binomial_high (h t : ℕ) :
    (h+1)*(h+1)^t ≤ (h+1)*h^t + t*(h+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ]
    have hm := Nat.mul_le_mul_right h ih
    have hh := Nat.zero_le (t*(h+1)^t)
    linarith only [hm,hh]

private theorem two_valued (h a b : ℕ) :
    (a+b)*((h+1)^a*h^b) ≤
      (a+b)*h^(a+b) + a*((h+1)^(a+b) - h^(a+b)) := by
  have hp := Nat.pow_le_pow_left (Nat.le_succ h) (a+b)
  have he : (a+b)*h^(a+b) + a*((h+1)^(a+b) - h^(a+b)) =
      b*h^(a+b) + a*(h+1)^(a+b) := by
    rw [add_mul,add_comm (a*h^(a+b)),add_assoc,← Nat.mul_add,
      Nat.add_sub_of_le hp]
  rw [he,pow_add,pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
  have h1 := Nat.mul_le_mul_left (a*(h+1)^a) (binomial_low h b)
  have h2 := Nat.mul_le_mul_left (b*h^b) (binomial_high h a)
  linarith only [h1,h2]

theorem exceptional_product (hh : H.card = h) :
    (∏ p ∈ univ \ H, I.trials (insert p H) p) ≤
      (h+1)^(I.exceptional H).card * h^((univ \ H) \ I.exceptional H).card := by
  let A := I.exceptional H
  let B := (univ \ H) \ A
  have hA : A ⊆ univ \ H := filter_subset _ _
  calc
    _ ≤ ∏ p ∈ univ \ H, (if p ∈ A then h+1 else h) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hle := I.trials_le (insert p H) p
      rw [card_insert_of_not_mem (mem_sdiff.mp hp).2,hh] at hle
      split
      · exact hle
      · rename_i hn
        have hne : I.trials (insert p H) p ≠ h+1 :=
          fun he => hn (mem_filter.mpr ⟨hp,he.trans (congrArg (· + 1) hh.symm)⟩)
        omega
    _ = _ := by
      rw [prod_ite,prod_const,prod_const]
      have ha : (univ \ H).filter (fun p => p ∈ A) = A := by
        ext p
        rw [mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hA h,h⟩⟩
      have hb : (univ \ H).filter (fun p => p ∉ A) = B := by ext; simp [B]
      rw [ha,hb]

private theorem by_holder (hh : H.card = h) :
    (n-h) * (∏ p ∈ univ \ H, I.trials (insert p H) p) ≤
      (n-h)*h^(n-h) + (I.exceptional H).card*((h+1)^(n-h)-h^(n-h)) := by
  let A := I.exceptional H
  let B := (univ \ H) \ A
  have hA : A ⊆ univ \ H := filter_subset _ _
  have hab : A.card + B.card = n-h := by
    rw [add_comm,card_sdiff_add_card_eq_card hA,card_sdiff (subset_univ _),hh]
    simp
  have hprod := I.exceptional_product hh
  have hmoment := two_valued h A.card B.card
  rw [hab] at hmoment
  exact le_trans (Nat.mul_le_mul_left _ hprod) hmoment

/-- Sharpens the elementary layer bound, with no division and no
restriction on h. For h=n the left side vanishes. -/
theorem occupancy_moment (h : ℕ) :
    (n-h)*(I.occupancy h).card ≤
      n.choose h*((n-h)*h^(n-h)) +
      n.choose (h+1)*((h+1)^(n-h)-h^(n-h)) := by
  rw [I.occupancy_formula,mul_sum]
  let S := powersetCard h (univ : Finset (Agent n))
  calc
    _ ≤ ∑ H ∈ S, ((n-h)*h^(n-h) +
          (I.exceptional H).card*((h+1)^(n-h)-h^(n-h))) := by
      exact sum_le_sum fun H hh => I.by_holder (mem_powersetCard.mp hh).2
    _ = S.card * ((n-h)*h^(n-h)) +
        (∑ H ∈ S, (I.exceptional H).card)*((h+1)^(n-h)-h^(n-h)) := by
      rw [sum_add_distrib,sum_const,← sum_mul]
      simp
    _ ≤ _ := by
      have hc : S.card = n.choose h := by simp [S,card_powersetCard]
      rw [hc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (I.exceptional_count h)) _

end StableMatching.Market
