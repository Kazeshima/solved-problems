import Rhombus.Burnside

/-!
# The even rows of the first column and OEIS A076454

The source definition of A076454 sums the numbers admitting precisely one
representation using two consecutive denominations. We identify the finite
set of these numbers before summing it.
-/

namespace Rhombus
open Finset

def coin (m : ℕ) (p : Pair) : ℕ := p.1*m + p.2*(m+1)

def pairs (m : ℕ) : Finset Pair := range (m+1) ×ˢ range m

def uniqueValues (m : ℕ) : Finset ℕ := (pairs m).image (coin m)

private theorem only_pair {m : ℕ} (hm : 1 ≤ m) {p q : Pair}
    (hp : p ∈ pairs m) (he : coin m q = coin m p) : q = p := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [pairs] at hp
  simp only [coin] at he
  have hr : d % m = b := by
    have h := congrArg (fun t => t % m) he
    rw [show c*m + d*(m+1) = d + m*(c+d) by ring,
        show a*m + b*(m+1) = b + m*(a+b) by ring] at h
    simpa [Nat.mod_eq_of_lt hp.2] using h
  have hd : d < m := by
    by_contra! h
    have h₁ := Nat.mod_add_div d m
    rw [hr] at h₁
    have h₂ : 1 ≤ d/m := Nat.div_pos h hm
    have h₃ : b + m ≤ d := by nlinarith
    nlinarith [Nat.mul_le_mul_right (m+1) h₃, Nat.mul_le_mul_right m (show a ≤ m by omega)]
  have heq : d = b := (Nat.mod_eq_of_lt hd).symm.trans hr
  subst d
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he)) rfl

/-- Membership in the finite image is precisely unique representability. -/
theorem mem_uniqueValues (m z : ℕ) (hm : 1 ≤ m) :
    z ∈ uniqueValues m ↔ ∃! p : Pair, coin m p = z := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨p,rfl,fun _ hq => only_pair hm hp hq⟩
  · rintro ⟨⟨a,b⟩,rfl,h⟩
    refine mem_image.mpr ⟨(a,b), ?_, rfl⟩
    simp [pairs]
    constructor
    · apply lt_of_not_ge
      intro ha
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
      have hh := h (c,b+m) (by simp only [coin]; ring)
      simp at hh
    · apply lt_of_not_ge
      intro hb
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
      have hh := h (a+(m+1),d) (by simp only [coin]; ring)
      simp at hh

private theorem sum_range_rat (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ)) = (n : ℚ) * (n-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem unique_sum (m : ℕ) (hm : 1 ≤ m) :
    ((∑ z ∈ uniqueValues m, z : ℕ) : ℚ) =
      (m : ℚ)*(m+1)*(2*(m : ℚ)^2-1)/2 := by
  unfold uniqueValues
  rw [sum_image (by
    intro p hp q _
    exact fun h => (only_pair hm hp h.symm).symm)]
  simp only [pairs, sum_product, coin]
  push_cast
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum, sum_range_rat]
  push_cast
  ring

theorem even_formula (m : ℕ) (hm : 1 ≤ m) :
    (count (2*m) 1 : ℚ) = (m : ℚ)*(m+1)*(2*(m : ℚ)^2-1)/2 := by
  by_cases h : m = 1
  · subst m
    norm_num [count_formula _ 1 le_rfl, value, poly, labelled, tri]
  rw [after_square (2*m) 1 le_rfl (by omega)]
  unfold value
  rw [show (2*m+1)/2 = m by omega, show (2*(2*m)-1)/2 = 2*m-1 by omega,
      Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  unfold poly labelled tri
  ring

/-- A233331(2m,1) equals the defining sum of A076454(m). -/
theorem even_bisection (m : ℕ) (hm : 1 ≤ m) :
    count (2*m) 1 = ∑ z ∈ uniqueValues m, z := by
  exact_mod_cast (even_formula m hm).trans (unique_sum m hm).symm

end Rhombus
