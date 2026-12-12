import LocalConvex.Analytic
import LocalConvex.Bridge

/-! Coscia and DeWitt, Locally Convex Words and Permutations,
Electronic Journal of Combinatorics 23(2), P2.10 (2016), Conjecture 6.1.
The coefficients count permutations with second differences at most k.
We use values 0,...,n-1 instead of 1,...,n. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

theorem count_exponential {k : ℕ} (hk : k ≤ 2) : Exponential (seriesOver ℝ (count k)) := by
  refine ⟨2,1,by norm_num,by norm_num,fun n => ?_⟩
  rw [seriesOver,coeff_mk,abs_of_nonneg (Nat.cast_nonneg _),one_mul]
  exact_mod_cast count_le hk n

theorem count_represents {k : ℕ} (hk : k ≤ 2) : Represents (seriesOver ℝ (count k)) (F k) := by
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), 2*|x| < 1 :=
    (continuousAt_const.mul continuousAt_id.abs).tendsto.eventually
      (gt_mem_nhds (show (2:ℝ)*|id 0| < 1 by norm_num))
  filter_upwards [ht] with x hx
  simp only [seriesOver,coeff_mk,F]
  exact (count_sum hk hx).hasSum

/-- Neither series is D-finite, over any field of characteristic zero. -/
theorem conjecture_6_1 (K : Type*) [Field K] [CharZero K] (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ¬ FormalDFinite (seriesOver K (count k)) := by
  intro h
  have h₁ : k ≤ 2 := by omega
  exact analytic_obstruction h₁ (by omega)
    (formal_to_analytic (count_represents h₁) (count_exponential h₁) (descend _ h))

theorem first_series (K : Type*) [Field K] [CharZero K] :
    ¬ FormalDFinite (seriesOver K (count 1)) := conjecture_6_1 K 1 (.inl rfl)

theorem second_series (K : Type*) [Field K] [CharZero K] :
    ¬ FormalDFinite (seriesOver K (count 2)) := conjecture_6_1 K 2 (.inr rfl)

end
end LocalConvex
