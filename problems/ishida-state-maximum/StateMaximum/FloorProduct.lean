import StateMaximum.Clipping

/-!
A denominator-free lower bound for products of grid widths. For every
unit by which a width is smaller than h, charge a factor (a+1)/a,
provided all widths are at least a.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum

private theorem scale_one (a c r : ℕ) (ha : a ≤ c) :
    a^r*(c+r) ≤ (a+1)^r*c := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = a * (a^r*(c+r)) + a^r*a := by ring
      _ ≤ a * ((a+1)^r*c) + (a+1)^r*c :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ a) _) ha)
      _ = _ := by ring

theorem floor_product {α : Type} [DecidableEq α] (D : Finset α) (q : α → ℕ)
    (a h B : ℕ) (ha : ∀ p ∈ D, a ≤ q p) (hb : ∑ p ∈ D, (h - q p) ≤ B) :
    a^B * h^D.card ≤ (a+1)^B * (∏ p ∈ D, q p) := by
  let r := fun p => h - q p
  let R := ∑ p ∈ D, r p
  have he : a^R * h^D.card ≤ (a+1)^R * (∏ p ∈ D, q p) := by
    unfold R
    rw [← prod_pow_eq_pow_sum,← prod_const,← prod_mul_distrib,
      ← prod_pow_eq_pow_sum (s := D) (a := a+1),← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hu : h ≤ q p + r p := by unfold r; omega
    exact (Nat.mul_le_mul_left _ hu).trans (scale_one _ _ _ (ha p hp))
  have hR : R + (B-R) = B := Nat.add_sub_of_le hb
  calc
    _ = (a^R * h^D.card) * a^(B-R) := by rw [mul_right_comm,← pow_add,hR]
    _ ≤ ((a+1)^R * (∏ p ∈ D, q p)) * (a+1)^(B-R) :=
      Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_succ a) _)
    _ = _ := by rw [mul_right_comm,← pow_add,hR]

end StateMaximum
