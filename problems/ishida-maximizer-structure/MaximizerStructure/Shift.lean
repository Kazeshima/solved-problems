import MaximizerStructure.Scaled
import MaximizerStructure.Coatom
import Mathlib.Data.Real.Sqrt

/-!
The uniform real shift. The single comparison (1,3) supplies the
positive root of the quadratic. Every other pair at total size at
least four admits even the slightly larger rational shift 51/40.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum
variable {a b : ℕ}

theorem exact_three : maximum 3 = 15 := by
  obtain ⟨A,hA⟩ := maximum_attained 3
  exact le_antisymm (hA ▸ exact_three_upper A) M_three.1

theorem M_five_lb : 104 ≤ maximum 5 := by
  have h := product_strict (a := 1) (b := 4) (by decide) (by decide)
  rw [M_one,show 1+4 = 5 by rfl] at h
  have := M_four.1
  omega

theorem M_six_lb : 318 ≤ maximum 6 := by
  have h := product_gain (a := 2) (b := 4) (by decide) (by decide)
  rw [M_two,show 2+4 = 6 by rfl] at h
  norm_num [floorReward] at h
  have := M_four.1
  omega

theorem rational_other (ha : 0 < a) (hb : 0 < b) (hs : 4 ≤ a+b)
    (h13 : ¬ (a = 1 ∧ b = 3)) (h31 : ¬ (a = 3 ∧ b = 1)) :
    1600 * (maximum a * maximum b) + 2040 * (maximum a + maximum b) + 561 ≤
      1600 * maximum (a+b) := by
  by_cases h : 4 ≤ a ∨ 4 ≤ b
  · exact rational_large ha hb h
  have hor : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 3) := by omega
  have := M_four.1
  have := M_five_lb
  have := M_six_lb
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [M_two,exact_three] <;> omega

/-- Admissibility uses every ordered pair of positive sizes at
total size at least four. -/
def Admissible (c : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → 4 ≤ a+b →
    ((maximum a : ℝ) + c) * ((maximum b : ℝ) + c) ≤ (maximum (a+b) : ℝ) + c

theorem admissible {c : ℝ} (hc : 0 ≤ c) (h : c ≤ Real.sqrt 86 - 8) :
    Admissible c := by
  have hs : (Real.sqrt 86)^2 = 86 := Real.sq_sqrt (by norm_num)
  have hc' : c^2 + 16*c ≤ 22 := by
    have := mul_self_le_mul_self (by linarith : 0 ≤ c+8)
      (by linarith : c+8 ≤ Real.sqrt 86)
    nlinarith
  have hr : c ≤ 51/40 := by
    by_contra! hbig
    nlinarith
  intro a b ha hb hsize
  have hl : (52 : ℝ) ≤ maximum 4 := by exact_mod_cast M_four.1
  by_cases h13 : a = 1 ∧ b = 3
  · obtain ⟨rfl,rfl⟩ := h13
    norm_num [M_one,exact_three]
    nlinarith
  by_cases h31 : a = 3 ∧ b = 1
  · obtain ⟨rfl,rfl⟩ := h31
    norm_num [M_one,exact_three]
    nlinarith
  have hm : (1600 : ℝ) * ((maximum a : ℝ) * maximum b) +
      2040 * ((maximum a : ℝ) + maximum b) + 561 ≤ 1600 * maximum (a+b) := by
    exact_mod_cast rational_other ha hb hsize h13 h31
  have hp : (0 : ℝ) ≤ (maximum a : ℝ) + maximum b + 51/40 + c - 1 := by
    have hu : (0 : ℝ) ≤ maximum a := Nat.cast_nonneg _
    have hv : (0 : ℝ) ≤ maximum b := Nat.cast_nonneg _
    linarith
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hr) hp]

theorem admissible_max : Admissible (Real.sqrt 86 - 8) := by
  have hs : (Real.sqrt 86)^2 = 86 := Real.sq_sqrt (by norm_num)
  exact admissible (by nlinarith [Real.sqrt_nonneg (86 : ℝ)]) le_rfl

end StateMaximum
