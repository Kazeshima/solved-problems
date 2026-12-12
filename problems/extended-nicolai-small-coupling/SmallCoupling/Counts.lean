import SmallCoupling.TwoRanks
import SmallCoupling.Higher
import SmallCoupling.Multiplicity

/-! Recover the unperturbed periodic count and organize the two splitting dimensions. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Fracton Graded

namespace Chain

variable {n : ℕ} (L : Chain (n+1) V) [FiniteDimensional ℂ V]

theorem periodic_count :
    (L.unperturbed:ℝ) * 4^(n+1) = (finrank ℂ V:ℝ) * periodic (n+1) := by
  have t := (row_count (q := (0 : End ℂ V)) (fun _ => rfl)
    L.nodes L.links L.nodes_apart L.links_apart L.node_link
    (fun _ => Mode.Avoids.zero _) (fun _ => Mode.Avoids.zero _)).2
  rw [zero_add,L.links_sum,← L.cubic_count] at t
  rw [unperturbed,← L.K₀_D]
  have z : LinearMap.range (0 : End ℂ V) = ⊥ := by
    ext x
    simp [LinearMap.mem_range,eq_comm]
  have d0 : count (0 : End ℂ V) = (finrank ℂ V:ℤ) := by
    change (finrank ℂ V:ℤ) - 2 * (finrank ℂ (LinearMap.range (0 : End ℂ V)):ℤ) = _
    rw [z,finrank_bot,Nat.cast_zero,mul_zero,sub_zero]
  rw [d0,Int.cast_natCast,Int.cast_natCast] at t
  exact t

theorem periodic_full (d : finrank ℂ V = 4^(n+1)) :
    (L.unperturbed:ℝ) = periodic (n+1) := by
  apply mul_right_cancel₀ (by positivity : (4:ℝ)^(n+1) ≠ 0)
  rw [L.periodic_count,d]
  push_cast
  ring

variable {r : ℕ} [NeZero r] (R : Chain r V) [Nontrivial V]

theorem slow_le : R.slow ≤ R.unperturbed := by
  rw [slow,unperturbed,R.residue_range,R.ker_T]
  exact Submodule.finrank_mono inf_le_left

theorem slow_twice :
    R.slow + R.unperturbed = finrank ℂ (LinearMap.ker (R.T^2).toLinearMap) := by
  rw [slow,unperturbed,← R.ker_T,R.residue_rank]

theorem quadratic_count :
    ((R.unperturbed - R.slow : ℕ):ℤ) = 2 * rk R.δ := by
  have t := R.residue_count
  rw [count] at t
  have a : (R.unperturbed:ℤ) = size R.K₀ := by rw [unperturbed,← R.K₀_D]; rfl
  change (R.slow:ℤ) = size R.K₀ - 2 * rk R.δ at t
  rw [Nat.cast_sub R.slow_le,a]
  omega

end Chain
end SmallCoupling
