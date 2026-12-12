import NextMoment.Coefficients
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Diagonal specialization of the multivariate response. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {m : V →₀ ℕ} {a u v : V} {U T : Finset V}

abbrev Series := PowerSeries ℝ

def uniform (V : Type*) : MvPolynomial V ℝ →+* Series :=
  eval₂Hom (PowerSeries.C ℝ) (fun _ => PowerSeries.X)

theorem constant_uniform (P : MvPolynomial V ℝ) :
    PowerSeries.constantCoeff ℝ (uniform V P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [uniform]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ => simp [uniform]

theorem uniform_monomial (m : V →₀ ℕ) (b : ℝ) :
    uniform V (monomial m b) = PowerSeries.C ℝ b * PowerSeries.X ^ m.degree := by
  rw [uniform,eval₂Hom_monomial]
  congr 1
  change (∏ i ∈ m.support, (PowerSeries.X : Series) ^ m i) =
    PowerSeries.X ^ ∑ i ∈ m.support, m i
  rw [prod_pow_eq_pow_sum]

theorem uniform_sum (P : MvPolynomial V ℝ) (n : ℕ) :
    PowerSeries.coeff ℝ n (uniform V P) =
    ∑ m ∈ P.support.filter (fun m => m.degree = n), coeff m P := by
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  rw [uniform_monomial,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  by_cases e : m.degree = n
  · simp [e]
  · simp [e,Ne.symm e]

theorem uniform_coeff (P : MvPolynomial V ℝ) (n : ℕ) (K : Finset (V →₀ ℕ))
    (hdeg : ∀ m ∈ K, m.degree = n)
    (hkeys : ∀ m ∈ P.support, m.degree = n → m ∈ K) :
    PowerSeries.coeff ℝ n (uniform V P) = ∑ m ∈ K, coeff m P := by
  rw [uniform_sum]
  have hs : P.support.filter (fun m => m.degree = n) ⊆ K :=
    fun m h => hkeys m (mem_filter.mp h).1 (mem_filter.mp h).2
  apply sum_subset hs
  intro m hm hn
  by_contra he
  exact hn (mem_filter.mpr ⟨mem_support_iff.mpr he,hdeg m hm⟩)

end
end NextMoment
