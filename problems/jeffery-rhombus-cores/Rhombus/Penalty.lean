import Rhombus.Triangle

/-!
# The polynomial contribution of one long sector

Let t be the corner threshold at the selected vertex, and u the other
threshold. For a gap of length n+r write m=t-1-r. The remaining three gaps
sum to u+1+m. Two of them have upper bounds depending on an index x in [1,m].
-/

namespace Rhombus.Corona
open Finset
noncomputable section

/-- Single long-sector correction, summed over all positions and excesses. -/
def penalty (t u : ℚ) : ℚ :=
  t*(t-1)*(t^3 + 21*t^2 + 76*t - 4 + 10*(t^2+16*t+42)*u + 10*(t+4)*u^2) / 120

def rowWeight (m u : ℚ) : ℚ :=
  m*(m^2 + (6*u+9)*m + 3*u^2 + 33*u + 2)/6

private theorem sum_U (m : ℕ) :
    (∑ x ∈ Icc 1 m, U x) = ((m : ℚ)^3+12*(m : ℚ)^2+35*m)/6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [← Nat.Icc_insert_succ_right (by omega : 1 ≤ m+1), sum_insert (by simp), ih]
    unfold U
    push_cast
    ring

private theorem sum_U_reflect (m : ℕ) :
    (∑ x ∈ Icc 1 m, U ((m+1-x : ℕ) : ℚ)) = ∑ x ∈ Icc 1 m, U x := by
  refine sum_bij' (fun x _ => m+1-x) (fun x _ => m+1-x) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x h
    simp at h ⊢ <;> omega

/-- The two caps vary together in such a way that their penalties add
to a pair of identical sums, read in opposite orders. -/
theorem sum_slices (m u : ℕ) (hu : 1 ≤ u) :
    (∑ x ∈ Icc 1 m, ∑ p ∈ cap (u+1+m) (u+x-1) (u+m-x),
      three (u+1+m) p) = rowWeight m u := by
  calc
    _ = ∑ x ∈ Icc 1 m,
        (T (↑(u+1+m : ℕ)) - U (↑(m+1-x : ℕ)) - U x) := by
      apply sum_congr rfl
      intro x hx
      simp only [mem_Icc] at hx
      rw [sum_cap _ _ _ (by omega) (by omega) (by omega),
          show u+1+m-(u+x-1)-1 = m+1-x by omega,
          show u+1+m-(u+m-x)-1 = x by omega]
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_U_reflect, sum_U]
      simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      unfold T rowWeight
      push_cast
      ring

/-- A discrete antiderivative with the upper limit `h` independent of `t`. -/
private def partialPenalty (h t u : ℚ) : ℚ :=
  let A := 6*u+9
  let B := 3*u^2+33*u+2
  ((t+1)*B*h*(h+1)/2 +
   ((t+1)*A-B)*h*(h+1)*(2*h+1)/6 +
   (t+1-A)*h^2*(h+1)^2/4 -
   h*(h+1)*(2*h+1)*(3*h^2+3*h-1)/30) / 6

set_option maxHeartbeats 600000 in
private theorem partial_sum (h : ℕ) (t u : ℚ) :
    (∑ m ∈ Icc 1 h, (t+1-m) * rowWeight m u) = partialPenalty h t u := by
  induction h with
  | zero => norm_num [partialPenalty]
  | succ h ih =>
    rw [← Nat.Icc_insert_succ_right (by omega : 1 ≤ h+1), sum_insert (by simp), ih]
    unfold rowWeight partialPenalty
    push_cast
    ring

theorem sum_penalty (t u : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (∑ m ∈ Icc 1 (t-1), ∑ x ∈ Icc 1 m,
      ∑ p ∈ cap (u+1+m) (u+x-1) (u+m-x),
        ((t : ℚ)+1-m) * three (u+1+m) p) = penalty t u := by
  calc
    _ = ∑ m ∈ Icc 1 (t-1), ((t : ℚ)+1-m) * rowWeight m u := by
      apply sum_congr rfl
      intro m _
      rw [← sum_slices m u hu, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
    _ = _ := by
      rw [partial_sum, Nat.cast_sub ht, Nat.cast_one]
      unfold partialPenalty penalty
      ring

end
end Rhombus.Corona
