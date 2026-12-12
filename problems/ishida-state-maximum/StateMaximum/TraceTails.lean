import StateMaximum.PotentialBound
import StateMaximum.HighOffers

/-!
Sample either the current draw or an independent outside position
against the ordinary loads. In both cases the one-step sampling law
bounds the expected exponential. These are the two uses of the
potential estimate in Sections 23 and 24.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [DecidableEq α] [Fintype α] {J : β → ℕ → α} {Ω : Finset β}
  {a u : ℝ} {D T t : ℕ}

def probe (J : β → ℕ → α) (t : ℕ) (r : β → α) (w : β) (s : ℕ) :=
  if s = t then r w else J w s

theorem probe_bound (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (ht : t ≤ T) {r : β → α} {d : ℕ} (hr : Upper Ω (probe J t r) d t) :
    d * (∑ w ∈ Ω, energy (centred (J w) a u t (some (r w)))) ≤ 96 * den α * Ω.card := by
  let f := fun w i => energy (centred (J w) a u t (some i))
  have ha : Adapted (probe J t r) t f := by
    intro w v hw
    have hc : ∀ s < t, J w s = J v s := by
      intro s hs
      simpa only [probe,if_neg hs.ne] using hw s hs
    funext i
    simp only [f,centred,values,ordinary,current,flow_agree _ hc]
  have hb := hr.draw _ (fun w i => (energy_pos _).le) ha
  simp only [probe,if_true] at hb
  refine hb.trans (le_trans ?_ (potential_bound sc sample t ht))
  apply sum_le_sum
  intro w _
  rw [P,Fintype.sum_option]
  exact le_add_of_nonneg_left (energy_pos _).le

theorem high_step (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (ht : t < T) (i : ℕ) :
    (D:ℝ) * (∑ w ∈ Ω, if i+1 ≤ current (J w) (t+1) then (1:ℝ) else 0) ≤
      exp (u*(t+1) - a*i) * (96 * den α * Ω.card) := by
  have he : probe J t (fun w => J w t) = J := by
    funext w s
    unfold probe
    split
    · rename_i h
      rw [h]
    · rfl
  have hr : Upper Ω (probe J t (fun w => J w t)) D t := by rw [he]; exact sample t ht
  have hb := probe_bound sc sample ht.le hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_nonneg _))
  rw [mul_left_comm _ (D:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  split
  · rename_i h
    rw [current_next,small] at h
    have hm : (i:ℝ) ≤ ordinary (J w) t (J w t) := by
      exact_mod_cast (show i ≤ ordinary (J w) t (J w t) by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (exp_nonneg _)) (exp_nonneg _))
    rw [← exp_add,one_le_exp_iff]
    change 0 ≤ u*(t+1) - a*i + (a*ordinary (J w) t (J w t) - u*(t+1))
    linarith [mul_le_mul_of_nonneg_left hm sc.a_min]
  · exact mul_nonneg (exp_nonneg _) (energy_pos _).le

/-- An explicit finite upper bound on the number of offers at
positions at least i+1, summed over all outcomes. -/
theorem first_level (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (i : ℕ) :
    (D:ℝ) * (∑ w ∈ Ω, (offers (J w) (i+1) T : ℝ)) ≤
      D * (Ω.card:ℝ) + (∑ t ∈ range T, exp (u*(t+1) - a*i)) * (96 * den α * Ω.card) := by
  let f := fun (t : ℕ) w => if i+1 ≤ current (J w) t then (1:ℝ) else 0
  have he : (∑ w ∈ Ω, (offers (J w) (i+1) T : ℝ)) ≤
      (Ω.card:ℝ) + ∑ t ∈ range T, ∑ w ∈ Ω, f (t+1) w := by
    rw [sum_comm (s := range T),show (Ω.card:ℝ) = ∑ _w ∈ Ω, (1:ℝ) by simp,
      ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have hu : (offers (J w) (i+1) T : ℝ) ≤ (offers (J w) (i+1) (T+1):ℝ) :=
      Nat.cast_le.mpr (by rw [offers_next]; omega)
    refine hu.trans ?_
    unfold offers
    rw [sum_range_succ']
    push_cast
    unfold f
    rw [add_comm]
    apply add_le_add_right
    split <;> norm_num
  have hs := sum_le_sum (s := range T) (fun t ht =>
    high_step sc sample (mem_range.mp ht) i)
  rw [← mul_sum,← sum_mul] at hs
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D)).trans ?_
  rw [mul_add]
  exact add_le_add_left hs _

theorem low_probe (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (ht : t ≤ T) {r : β → α} {d : ℕ} (hr : Upper Ω (probe J t r) d t) (k : ℕ) :
    (d:ℝ) * (∑ w ∈ Ω, if ordinary (J w) t (r w) ≤ k then (1:ℝ) else 0) ≤
      exp (a*k - u*(t+1)) * (96 * den α * Ω.card) := by
  have hb := probe_bound sc sample ht hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_nonneg _))
  rw [mul_left_comm _ (d:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  split
  · rename_i h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (exp_nonneg _)) (exp_nonneg _))
    rw [← exp_add,one_le_exp_iff]
    change 0 ≤ a*k - u*(t+1) + -(a*ordinary (J w) t (r w) - u*(t+1))
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) sc.a_min]
  · exact mul_nonneg (exp_nonneg _) (energy_pos _).le

end StateMaximum.Allocation
