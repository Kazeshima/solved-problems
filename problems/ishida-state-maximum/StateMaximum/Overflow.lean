import StateMaximum.HighOffers
import StateMaximum.Sampling

/-!
The double-exponential estimate uses only one-step sample caps,
not independence. In particular all offer counters can depend on the
entire exposed history, with the current draw still to be made.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [DecidableEq α] [Fintype α] {Ω : Finset β} {J : β → ℕ → α}
  {i D t : ℕ}

private def test (i b t : ℕ) (j : ℕ → α) (r : α) : ℕ :=
  if selected j i b t ∧ i ≤ ordinary j t r then 1 else 0

private theorem Upper.one_hit (hs : Upper Ω J D t) (hi : 0 < i) (b : ℕ) :
    D * (∑ u ∈ Ω, test i b t (J u) (J u t)) ≤
      b * (∑ u ∈ Ω, if selected (J u) i b t then 1 else 0) := by
  have ha : Adapted J t (fun u => test i b t (J u)) := by
    intro u v he
    funext r
    simp only [test,ordinary,flow_agree _ he,selected_agree _ i b he]
  refine (hs.draw_nat _ ha).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hh : selected (J u) i b t
  · have hm := (tall_count (J u) i hi t).trans hh.2.le
    simpa [test,hh,← sum_filter,tall] using hm
  · simp [test,hh]

theorem hit_mass (hi : 0 < i) (b T : ℕ) (hs : ∀ t < T, Upper Ω J D t) :
    D * (∑ u ∈ Ω, hits (J u) i b T) ≤ Ω.card * b^2 := by
  have hm := sum_le_sum (s := range T) (fun t ht =>
    (hs t (mem_range.mp ht)).one_hit hi b)
  rw [← mul_sum,← mul_sum,sum_comm (s := range T),sum_comm (s := range T)] at hm
  refine hm.trans ?_
  simp_rw [selected_count]
  rw [mul_sum]
  calc
    _ ≤ ∑ _u ∈ Ω, b * b := sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (min_le_left _ _)
    _ = _ := by simp [sq]

/-- Divide by D times B to get the upper-tail estimate of Section 23.
This integer version works for floor thresholds at the current level
and the first excluded integer at the next level. -/
theorem overflow_bound (hi : 0 < i) (b B T : ℕ) (hs : ∀ t < T, Upper Ω J D t) :
    let F := Ω.filter (fun u => offers (J u) i T ≤ b ∧ B ≤ offers (J u) (i+1) T)
    D * (F.card * B) ≤ Ω.card * b^2 := by
  let F := Ω.filter (fun u => offers (J u) i T ≤ b ∧ B ≤ offers (J u) (i+1) T)
  refine le_trans (Nat.mul_le_mul_left _ ?_) (hit_mass hi b T hs)
  have he : F.card * B = ∑ _u ∈ F, B := by simp
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset (show F ⊆ Ω from filter_subset _ _))
  apply sum_le_sum
  intro u hu
  obtain ⟨hb,hB⟩ := (mem_filter.mp hu).2
  exact hB.trans (next_level _ i b hi _ hb)

end StateMaximum.Allocation
