import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Formal D-finiteness and descent for series with natural coefficients. -/
namespace LocalConvex
noncomputable section
open PowerSeries

/-- Formal D-finiteness, stated in the formal power series ring itself. -/
def FormalDFinite {R : Type*} [CommSemiring R] (s : PowerSeries R) : Prop :=
  ∃ (m : ℕ) (p : ℕ → Polynomial R), p m ≠ 0 ∧
    ∑ j ∈ Finset.range (m+1),
      (p j : PowerSeries R) * (derivative R)^[j] s = 0

def seriesOver (R : Type*) [CommSemiring R] (a : ℕ → ℕ) : PowerSeries R :=
  mk fun n => (a n : R)

def derivedCount (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => a
  | j+1 => fun n => derivedCount a j (n+1)*(n+1)

theorem coeff_derived (R : Type*) [CommSemiring R] (a : ℕ → ℕ) (j n : ℕ) :
    coeff R n ((derivative R)^[j] (seriesOver R a)) = (derivedCount a j n : R) := by
  induction j generalizing n with
  | zero => simp [seriesOver,derivedCount]
  | succ j ih =>
    rw [Function.iterate_succ_apply',coeff_derivative,ih]
    simp [derivedCount]

variable {K : Type*} [Field K]

/-- Project every coefficient by an additive map. -/
def projected (φ : K →+ ℝ) (p : Polynomial K) : Polynomial ℝ :=
  ⟨Finsupp.mapRange φ (map_zero φ) p.toFinsupp⟩

theorem coeff_projected (φ : K →+ ℝ) (p : Polynomial K) (n : ℕ) :
    (projected φ p).coeff n = φ (p.coeff n) := rfl

theorem projected_mul (φ : K →+ ℝ) (p : Polynomial K) (a : ℕ → ℕ) (j n : ℕ) :
    coeff ℝ n ((projected φ p : PowerSeries ℝ) * (derivative ℝ)^[j] (seriesOver ℝ a)) =
    φ (coeff K n ((p : PowerSeries K) * (derivative K)^[j] (seriesOver K a))) := by
  rw [coeff_mul,coeff_mul,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_projected,coeff_derived,coeff_derived]
  simpa only [nsmul_eq_mul,mul_comm] using
    (map_nsmul φ (derivedCount a j d.2) (p.coeff d.1)).symm

theorem additive_map [CharZero K] (p : Polynomial K) (hp : p ≠ 0) :
    ∃ φ : K →+ ℝ, projected φ p ≠ 0 := by
  rw [Ne,Polynomial.ext_iff,not_forall] at hp
  obtain ⟨n,hn⟩ := hp
  rw [Polynomial.coeff_zero,← Module.forall_dual_apply_eq_zero_iff (K:=ℚ),not_forall] at hn
  obtain ⟨f,hf⟩ := hn
  let φ : K →+ ℝ := (algebraMap ℚ ℝ).toAddMonoidHom.comp f.toAddMonoidHom
  refine ⟨φ,fun h => ?_⟩
  have hh := Polynomial.ext_iff.mp h n
  rw [coeff_projected,Polynomial.coeff_zero] at hh
  exact hf ((map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp hh)

theorem descend [CharZero K] (a : ℕ → ℕ) (h : FormalDFinite (seriesOver K a)) :
    FormalDFinite (seriesOver ℝ a) := by
  obtain ⟨m,p,hm,ho⟩ := h
  obtain ⟨φ,hφ⟩ := additive_map (p m) hm
  refine ⟨m,fun j => projected φ (p j),hφ,?_⟩
  ext n
  have hh := congrArg (fun z => φ (coeff K n z)) ho
  simpa only [map_sum,map_zero,projected_mul] using hh

end
end LocalConvex
