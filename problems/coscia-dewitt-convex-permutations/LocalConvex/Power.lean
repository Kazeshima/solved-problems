import LocalConvex.Formal
import Mathlib.RingTheory.Algebraic.Defs

/-! Extract a real-coefficient algebraic relation from any algebraic
dependence over a characteristic-zero polynomial ring. -/
namespace LocalConvex
noncomputable section
open PowerSeries

theorem natural_powers (R : Type*) [CommSemiring R] (a : ℕ → ℕ) (j n : ℕ) :
    coeff R n ((seriesOver R a)^j) = (coeff ℕ n ((seriesOver ℕ a)^j) : R) := by
  let f := Nat.castRingHom R
  have he : seriesOver R a = PowerSeries.map f (seriesOver ℕ a) := by
    ext d
    simp [seriesOver,coeff_map,f]
  rw [he,← map_pow,coeff_map]
  rfl

variable {K : Type*} [Field K]

theorem projected_power (φ : K →+ ℝ) (p : Polynomial K) (a : ℕ → ℕ) (j n : ℕ) :
    coeff ℝ n ((projected φ p : PowerSeries ℝ) * (seriesOver ℝ a)^j) =
      φ (coeff K n ((p : PowerSeries K) * (seriesOver K a)^j)) := by
  rw [coeff_mul,coeff_mul,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_projected,natural_powers,natural_powers K]
  simpa only [nsmul_eq_mul,mul_comm] using
    (map_nsmul φ (coeff ℕ d.2 ((seriesOver ℕ a)^j)) (p.coeff d.1)).symm

theorem polynomial_action (p : Polynomial K) (s : PowerSeries K) :
    p • s = (p : PowerSeries K) * s := by
  rw [Algebra.smul_def,PowerSeries.algebraMap_apply']
  congr 1

theorem algebraic_real [CharZero K] (a : ℕ → ℕ)
    (h : IsAlgebraic (Polynomial K) (seriesOver K a)) :
    ∃ (m : ℕ) (p : ℕ → Polynomial ℝ), p m ≠ 0 ∧
      ∑ j ∈ Finset.range (m+1), (p j : PowerSeries ℝ) * (seriesOver ℝ a)^j = 0 := by
  obtain ⟨P,hP,hE⟩ := h
  have hm : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨φ,hφ⟩ := additive_map _ hm
  refine ⟨P.natDegree,fun j => projected φ (P.coeff j),hφ,?_⟩
  rw [Polynomial.aeval_eq_sum_range] at hE
  simp only [polynomial_action] at hE
  ext n
  have hh := congrArg (fun z => φ (coeff K n z)) hE
  simpa only [map_sum,map_zero,projected_power] using hh

end
end LocalConvex
