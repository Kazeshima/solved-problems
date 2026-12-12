import StateMaximum.Coverage

/-!
Numerical conditions for the two coupon tails. This form depends
only on h, D and the two sampling horizons, with no sample count.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

def couponDen (h D t : ℕ) :=
  (D^t)^2 * ((h-1)^t * h + (h-2)^t * (h*(h-1)))

def couponNum (h D t : ℕ) := h^t * ((D-1)^t * h)^2

structure CouponOK (h D t T : ℕ) : Prop where
  positive : 0 < couponDen h D t
  early : 7 * couponDen h D t ≤ 8 * couponNum h D t
  late : 8 * ((h-1)^T * h) ≤ h^T

variable {α β : Type} [Fintype α] {J : β → ℕ → α} {Ω : Finset β} {D h t T : ℕ}

theorem coupon_tails (hh : Fintype.card α = h) (hh' : 0 < h) (ht : t ≤ T)
    (hu : ∀ s < T, Upper Ω J D s) (hl : ∀ s < T, Lower Ω J h s)
    (hc : CouponOK h D t T) :
    8 * (Ω.filter (fun w => missing (J w) t = 0)).card ≤ Ω.card ∧
    8 * (incomplete Ω J T).card ≤ Ω.card := by
  have he := (coverage_bounds t hh (fun s hs => hu s (hs.trans_le ht))
    (fun s hs => hl s (hs.trans_le ht))).2
  have hf := (coverage_bounds T hh hu hl).1
  constructor
  · have hs : (Ω.filter (fun w => missing (J w) t = 0)).card +
        (incomplete Ω J t).card = Ω.card := by
      unfold incomplete
      have hm := filter_card_add_filter_neg_card_eq_card (s := Ω)
        (fun w => 0 < missing (J w) t)
      simpa [add_comm] using hm
    by_cases hn : Ω.card = 0
    · omega
    have hu : couponNum h D t * Ω.card ≤ couponDen h D t * (incomplete Ω J t).card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
      unfold couponNum couponDen
      calc
        _ = h^t * ((D-1)^t * (Ω.card*h))^2 := by ring
        _ ≤ _ := he
        _ = _ := by ring
    have hd := Nat.mul_le_mul_right Ω.card hc.early
    have hv : 7 * Ω.card ≤ 8 * (incomplete Ω J t).card := by
      apply Nat.le_of_mul_le_mul_left _ hc.positive
      calc
        _ = 7 * couponDen h D t * Ω.card := by ring
        _ ≤ _ := hd
        _ = 8 * (couponNum h D t * Ω.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hu
        _ = _ := by ring
    omega
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hh' (n := T))
    calc
      _ = 8 * (h^T * (incomplete Ω J T).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 hf
      _ = 8 * ((h-1)^T * h) * Ω.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc.late

end StateMaximum.Allocation
