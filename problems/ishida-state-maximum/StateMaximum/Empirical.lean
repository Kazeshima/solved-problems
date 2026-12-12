import StateMaximum.Tilt

/-!
For two independent uniform draws from a finite centered vector,
the expected cost of the smaller entry is below the mean slope by
a term proportional to the total potential, up to a constant.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

def charge (a x : ℝ) : ℝ := slope x + 4*a * energy x

theorem charge_safe {a x M : ℝ} (ha : 0 ≤ a) (hm : exp (-x) ≤ M) :
    0 ≤ charge a x + M := by
  have hp := mul_nonneg (show 0 ≤ 4*a by linarith) (energy_pos x).le
  unfold charge slope
  linarith [exp_nonneg x]

private theorem charge_one {a : ℝ} (hb : a ≤ 1/1000) (x y : ℝ) :
    2 * charge a (min x y) ≤
      slope x + slope y - variation x y + (1/100)*(energy x + energy y) := by
  have hm : energy (min x y) ≤ energy x + energy y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (energy_pos _).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (energy_pos _).le
  have hs := mul_le_mul (show 8*a ≤ 1/100 by linarith) hm
    (energy_pos _).le (show (0:ℝ) ≤ 1/100 by norm_num)
  unfold charge
  linarith [slope_pair x y]

variable {ι : Type} [Fintype ι]

theorem uniform_pair {a : ℝ} (hb : a ≤ 1/1000)
    (z : ι → ℝ) (hz : ∑ j, z j = 0) :
    (∑ i, ∑ j, charge a (min (z i) (z j))) ≤
      (Fintype.card ι : ℝ) * (∑ i, slope (z i)) -
      (3/20) * (Fintype.card ι : ℝ) * (∑ i, energy (z i)) +
      (Fintype.card ι : ℝ)^2 := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => charge_one hb (z i) (z j)))
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul] at hs
  have hn := mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
    (sum_nonneg (s := univ) (fun i _ => (energy_pos (z i)).le))
  linarith [spread_bound z hz,sq_nonneg (Fintype.card ι : ℝ)]

theorem include_current (f : Option ι → Option ι → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i, ∑ j, f (some i) (some j)) ≤ ∑ i, ∑ j, f i j := by
  rw [Fintype.sum_option]
  refine le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => hf _ _)) ?_
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (hf _ _)

end StateMaximum.Allocation
