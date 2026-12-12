import ConvexGrowth.Multiplicity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Sum the lengths charged to the bounded-overlap intervals. -/
namespace ConvexGrowth
open Finset

variable {H T : Finset ℕ} {S A B N : ℕ} {stop loss : ℕ → ℕ}

theorem count_positions (h u : ℕ) (hu : u ≤ N) :
    u - h = ∑ y ∈ range N, if h ≤ y ∧ y < u then 1 else 0 := by
  have he : (range N).filter (fun y => h ≤ y ∧ y < u) = Ico h u := by
    ext y
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.mul_one,Nat.card_Ico,Nat.cast_id]

theorem total_charge (ht : 0 ∈ T) (hw : WindowCount H S A)
    (hg : GapCount H T A) (hf : FirstMarker H T S stop)
    (hN : ∀ h ∈ H, stop h + S ≤ N) :
    (∑ h ∈ H, (stop h+S-h)) ≤ N*(3*A) := by
  calc
    _ = ∑ h ∈ H, ∑ y ∈ range N, if h ≤ y ∧ y < stop h+S then 1 else 0 := by
      exact sum_congr rfl (fun h hh => count_positions h _ (hN h hh))
    _ = ∑ y ∈ range N, ∑ h ∈ H, if h ≤ y ∧ y < stop h+S then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _ ∈ range N, 3*A := by
      apply sum_le_sum
      intro y _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.mul_one]
      exact three_windows ht hw hg hf y
    _ = _ := by simp

theorem total_loss (ht : 0 ∈ T) (hw : WindowCount H S A)
    (hg : GapCount H T A) (hf : FirstMarker H T S stop)
    (hN : ∀ h ∈ H, stop h + S ≤ N)
    (hcost : ∀ h ∈ H, B * loss h ≤ 3*(stop h+S-h)) :
    B * (∑ h ∈ H, loss h) ≤ 3*(N*(3*A)) := by
  apply le_trans _ (Nat.mul_le_mul_left 3 (total_charge ht hw hg hf hN))
  rw [mul_sum,mul_sum]
  exact sum_le_sum hcost

end ConvexGrowth
