import LocalConvex.Clearing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Bounds allowing term-by-term differentiation at the origin. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

/-- At most exponential coefficient growth. -/
def Exponential (s : PowerSeries ℝ) : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ n : ℕ, |coeff ℝ n s| ≤ C * A ^ n

/-- The formal power series adds up to f throughout a neighborhood of zero. -/
def Represents (s : PowerSeries ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun n => coeff ℝ n s * x^n) (f x)

variable {s : PowerSeries ℝ} {f : ℝ → ℝ}

theorem Exponential.deriv (h : Exponential s) : Exponential (derivative ℝ s) := by
  obtain ⟨A,C,hA,hC,hc⟩ := h
  refine ⟨2*A,C*A,by positivity,by positivity,fun n => ?_⟩
  have hn : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (show n+1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  rw [coeff_derivative,abs_mul,abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  refine (mul_le_mul (hc (n+1)) hn (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ,mul_pow]
  ring

theorem Exponential.major (h : Exponential s) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ x ∈ Set.Ioo (-r) r, ‖coeff ℝ n s * x^n‖ ≤ u n := by
  obtain ⟨A,C,hA,hC,hc⟩ := h
  let r := 1/(2*A)
  have hr : 0 < r := by unfold r; positivity
  have hh : A*r < 1 := by
    unfold r
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨r,hr,fun n => C * (A*r)^n, (summable_geometric_of_lt_one (by positivity) hh).mul_left _,
    fun n x hx => ?_⟩
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,mul_pow,← mul_assoc]
  exact mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hx).le _) (by positivity)
    (by positivity)

end
end LocalConvex
