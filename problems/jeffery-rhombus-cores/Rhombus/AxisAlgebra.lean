import Rhombus.Cuts
import Rhombus.Palindromes
import Rhombus.Complement

/-!
# Weighted diagonal-reflection sums

Scaling a palindrome count by 2^a makes it a step function of the selected
index a. The product involves four regions of the triangularly cut square.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def plateau (P j a : ℕ) : ℚ := 2^P - (if a ≤ j/2 then 2^(j/2) else 0)

def numerator (P j : ℕ) : ℚ :=
  (2^P)^2 * D P j - 2*2^P*2^(j/2) * E P j +
  (2^(j/2))^2 * (if j%2 = 0 then 2 else 0)

def axis (n j : ℕ) : ℚ :=
  numerator ((n+j)/2) j / 2^(j+1) - (if (n+j)%2 = 0 then 1 else 0)

theorem scaled_pal (n j a : ℕ) (hj : 1 ≤ j) (hn : j < n) (ha : a ≤ (n+j)/2) :
    2^a * ((pals n (n+j-2*a)).card : ℚ) = plateau ((n+j)/2) j a := by
  rw [card_pals n _ (by omega) (by omega), mul_sub, ← pow_add,
      show a + (n+j-2*a)/2 = (n+j)/2 by omega]
  unfold plateau
  by_cases h : a ≤ j/2
  · rw [if_pos h, if_pos (by omega), ← pow_add, show a+(n+j-2*a-n)/2 = j/2 by omega]
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem expanded_term (P j a b : ℕ) :
    plateau P j a * plateau P j b * boundary j (a,b) =
      (2^P)^2 * boundary j (a,b) -
      2^P * 2^(j/2) * ((if a ≤ j/2 then boundary j (a,b) else 0) +
        (if b ≤ j/2 then boundary j (a,b) else 0)) +
      (2^(j/2))^2 * (if a ≤ j/2 ∧ b ≤ j/2 then boundary j (a,b) else 0) := by
  by_cases ha : a ≤ j/2 <;> by_cases hb : b ≤ j/2 <;>
    simp only [plateau,ha,hb,↓reduceIte,and_self,and_false,false_and] <;> ring

theorem sum_plateau (P j : ℕ) (hj : 1 ≤ j) (hp : j ≤ P) :
    (∑ p ∈ cut P j, plateau P j p.1 * plateau P j p.2 * boundary j p) =
      numerator P j := by
  calc
    _ = ∑ p ∈ cut P j,
      ((2^P)^2 * boundary j p -
       2^P * 2^(j/2) * ((if p.1 ≤ j/2 then boundary j p else 0) +
         (if p.2 ≤ j/2 then boundary j p else 0)) +
       (2^(j/2))^2 * (if p.1 ≤ j/2 ∧ p.2 ≤ j/2 then boundary j p else 0)) := by
      exact sum_congr rfl fun p _ => expanded_term P j p.1 p.2
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
        sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
        sum_boundary P j hj hp,sum_first_half P j hp,sum_second_half P j hp,
        sum_both_halves P j hj hp]
      unfold numerator
      ring

private theorem ways_short (n r : ℕ) (hn : 2 ≤ n) (hr : r < n) :
    2*ways n r = 2^r*w r := by
  by_cases h : r = 0
  · simp [h,ways_zero n hn,w]
  · rw [ways_positive n r hn (by omega) hr]
    simp [w,h]

set_option maxHeartbeats 400000 in
theorem scaled_product (n j a b : ℕ) (hj : 1 ≤ j) (hn : j < n)
    (ha : a ≤ (n+j)/2) (hb : b ≤ (n+j)/2) (hs : j ≤ a+b) :
    2^(j+1) * (((pals n (n+j-2*a)).card : ℚ) * (pals n (n+j-2*b)).card * ways n (a+b-j)) =
      plateau ((n+j)/2) j a * plateau ((n+j)/2) j b * boundary j (a,b) -
      (if a+b-j = n then 2^(j+1) else 0) := by
  rw [← scaled_pal n j a hj hn ha, ← scaled_pal n j b hj hn hb]
  let A : ℚ := (pals n (n+j-2*a)).card
  let B : ℚ := (pals n (n+j-2*b)).card
  have he : 2^a*A * (2^b*B) = (2:ℚ)^j*2^(a+b-j)*(A*B) := by
    rw [← pow_add, show j+(a+b-j) = a+b by omega,pow_add]
    ring
  change 2^(j+1) * (A*B*ways n (a+b-j)) =
    2^a*A * (2^b*B) * w (a+b-j) - _
  rw [he,pow_succ]
  by_cases h : a+b-j = n
  · have hp : ((pals n 0).card : ℚ) = 1 := by
      rw [card_pals n 0 (by omega) (by omega)]
      simp [show ¬ n ≤ 0 by omega]
    have hA : A = 1 := by unfold A; rw [show n+j-2*a = 0 by omega,hp]
    have hB : B = 1 := by unfold B; rw [show n+j-2*b = 0 by omega,hp]
    rw [hA,hB,if_pos h,h,show w n = 1 by simp [w,show n ≠ 0 by omega]]
    linear_combination (2:ℚ)^j * ways_full n (by omega)
  · rw [if_neg h]
    linear_combination (2:ℚ)^j * A * B * ways_short n (a+b-j) (by omega) (by omega)

end
end Rhombus.Corona
