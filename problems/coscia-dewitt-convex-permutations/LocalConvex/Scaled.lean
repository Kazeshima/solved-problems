import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scaled analytic numerators for iterated derivatives of quotients. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {U V D : ℝ → ℝ} {x : ℝ}

/-- The numerator after j differentiations of U / D^n. -/
def scaled (D U : ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => U
  | j+1 => fun x => D x * deriv (scaled D U n j) x -
      ((n+j:ℕ) : ℝ) * deriv D x * scaled D U n j x

theorem scaled_analytic (hd : AnalyticAt ℝ D x) (hu : AnalyticAt ℝ U x) (n j : ℕ) :
    AnalyticAt ℝ (scaled D U n j) x := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    exact (hd.mul ih.deriv).sub ((analyticAt_const.mul hd.deriv).mul ih)

theorem scaled_ne (hd : D x = 0) (hd' : deriv D x ≠ 0) (hu : U x ≠ 0) {n : ℕ}
    (hn : 0 < n) (j : ℕ) : scaled D U n j x ≠ 0 := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    simp only [scaled,hd,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by positivity) hd') ih)

theorem quot_deriv (hd : AnalyticAt ℝ D x) (hu : AnalyticAt ℝ U x) (hdx : D x ≠ 0) (n : ℕ) :
    deriv (fun z => U z / D z ^ n) x =
      (D x * deriv U x - (n:ℝ) * deriv D x * U x) / D x ^ (n+1) := by
  have hd' := hd.differentiableAt
  rw [deriv_div hu.differentiableAt (hd'.pow n) (pow_ne_zero _ hdx),deriv_pow'' n hd']
  cases n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,sub_zero,pow_one]
    field_simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ,pow_succ]
    field_simp
    ring

theorem quot_iter (hd : AnalyticAt ℝ D x) (hu : AnalyticAt ℝ U x) (hdx : D x ≠ 0) (n j : ℕ) :
    iteratedDeriv j (fun z => U z / D z ^ n) x = scaled D U n j x / D x ^ (n+j) := by
  induction j generalizing x with
  | zero => simp [scaled]
  | succ j ih =>
    have he : iteratedDeriv j (fun z => U z / D z ^ n) =ᶠ[𝓝 x]
        fun z => scaled D U n j z / D z ^ (n+j) := by
      filter_upwards [hd.eventually_analyticAt,hu.eventually_analyticAt,
        hd.continuousAt.eventually_ne hdx] with z h₁ h₂ h₃
      exact ih h₁ h₂ h₃
    rw [iteratedDeriv_succ,he.deriv.eq_of_nhds,
        quot_deriv hd (scaled_analytic hd hu n j) hdx,scaled,← Nat.add_assoc]

theorem iter_congr (h : U =ᶠ[𝓝 x] V) (j : ℕ) :
    iteratedDeriv j U =ᶠ[𝓝 x] iteratedDeriv j V := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [iteratedDeriv_succ,iteratedDeriv_succ]; exact ih.deriv

end
end LocalConvex
