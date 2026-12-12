import StateMaximum.Deficit
import Mathlib.Tactic.Ring

/-!
A denominator-free form of the product estimate. Clip each free
width at a=h-K and allow one multiplicative factor (a+1)/a for
every excess unit. This avoids real logarithms in the finite theorem.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum

private theorem lift_one (a r : ℕ) :
    a^r*(a+r) ≤ a*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = a*(a^r*(a+r)) + a*a^r := by ring
      _ ≤ a*(a*(a+1)^r) + a*(a+1)^r :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _))
      _ = _ := by ring

theorem clip_product {α : Type} [DecidableEq α] (D : Finset α) (q : α → ℕ)
    (a B : ℕ) (hb : ∑ p ∈ D, (q p - a) ≤ B) :
    a^B * (∏ p ∈ D, q p) ≤ a^D.card * (a+1)^B := by
  let r := fun p => q p - a
  let R := ∑ p ∈ D, r p
  have he : a^R * (∏ p ∈ D, q p) ≤ a^D.card * (a+1)^R := by
    unfold R
    rw [← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_pow_eq_pow_sum (s := D)
      (a := a+1),← prod_const,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p _
    have h : q p ≤ a + r p := by unfold r; omega
    exact (Nat.mul_le_mul_left _ h).trans (lift_one _ _)
  have hR : R + (B-R) = B := Nat.add_sub_of_le hb
  calc
    _ = (a^R * (∏ p ∈ D, q p)) * a^(B-R) := by
      rw [mul_right_comm,← pow_add,hR]
    _ ≤ (a^D.card * (a+1)^R) * (a+1)^(B-R) :=
      Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_succ a) _)
    _ = _ := by rw [mul_assoc,← pow_add,hR]

private theorem extra (h q K : ℕ) (hk : K ≤ h) (hq : q ≤ h+1) :
    q - (h-K) ≤ 1 + ∑ i ∈ range K, (if h-(i+1) < q then 1 else 0 : ℕ) := by
  induction K with
  | zero => simp; omega
  | succ k ih =>
    have h := ih (by omega)
    rw [sum_range_succ]
    split <;> omega

end StateMaximum

namespace StableMatching.Market
open StateMaximum
variable {n h K B : ℕ} (I : Market n) {H : Finset (Agent n)}

theorem clipped_grid (hh : H.card = h) (hk : K ≤ h)
    (hb : ∑ i ∈ range K, (I.frontier (h-(i+1)) H \ H).card ≤ B) :
    (h-K)^(n+B) * (∏ p ∈ univ \ H, I.trials (insert p H) p) ≤
      (h-K)^(n-h) * (h-K+1)^(n+B) := by
  let f := fun (p : Agent n) i =>
    if h-(i+1) < I.trials (insert p H) p then 1 else (0 : ℕ)
  have hc : (univ \ H).card = n-h := by rw [card_sdiff (subset_univ _),hh]; simp
  have he : ∀ i, (∑ p ∈ univ \ H, f p i) = (I.frontier (h-(i+1)) H \ H).card := by
    intro i
    have eq : (univ \ H).filter (fun p => h-(i+1) < I.trials (insert p H) p) =
        I.frontier (h-(i+1)) H \ H := by ext; simp [and_comm]
    unfold f
    rw [← sum_filter,eq,sum_const]
    simp
  rw [← hc]
  apply clip_product
  calc
    _ ≤ ∑ p ∈ univ \ H, (1 + ∑ i ∈ range K, f p i) := by
      apply sum_le_sum
      intro p hp
      have hq := I.trials_le (insert p H) p
      rw [card_insert_of_not_mem (mem_sdiff.mp hp).2,hh] at hq
      exact StateMaximum.extra _ _ _ hk hq
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,hc,sum_comm]
      simp_rw [he]
      simp only [nsmul_eq_mul,mul_one]
      exact Nat.add_le_add (Nat.sub_le _ _) hb

end StableMatching.Market
