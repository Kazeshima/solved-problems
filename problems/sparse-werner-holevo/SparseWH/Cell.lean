import SparseWH.Hollow

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {n : ℕ} {R : Type} [Fintype R]
variable {w : R → ℂ} {U : R → Operator n}

/-- Coordinate norm identity for an arbitrary shortest implementation. -/
theorem cell_total (h : ∀ X, mixture w U X = channel X) (hc : Fintype.card R = target n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    2 * ∑ i, Complex.normSq (U i a b) = (n:ℝ) * (1 + if a=b then 1 else 0) := by
  have he := (implements_iff w U).mp h a b a b
  have hw (i : R) : w i * n = 2 * ((n:ℂ)+1)⁻¹ := by
    simpa [hs_unitary (hu i),pick] using weighted_hs h hc i i
  have hg (i : R) :
      n * (w i * U i a b * conj (U i a b)) =
        ((n:ℂ)+1)⁻¹ * (2 * Complex.normSq (U i a b)) := by
    rw [← Complex.mul_conj]
    linear_combination U i a b * conj (U i a b) * hw i
  have he' := congrArg (fun z : ℂ => n*z) he
  simp only [amplitude,mul_sum,hg,pair_self] at he'
  simp only [← mul_sum] at he'
  have hv : ((n:ℂ)+1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show n+1 ≠ 0 by omega))
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hv
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,he']
  by_cases hab : a=b <;> simp [hab] <;> ring

def Diagonal (X : Operator n) := ∀ a b, a ≠ b → X a b = 0

theorem diag_mass {X : Operator n} (hu : X ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hd : Diagonal X) (a) : Complex.normSq (X a a) = 1 := by
  have he := (toGood hu (by
    ext x y
    by_cases h : x=y
    · subst y
      rfl
    simp [hd x y h, hd y x (Ne.symm h)])).gram a a
  rw [pick_yes rfl,sum_eq_single a] at he
  · rw [Complex.mul_conj] at he
    exact_mod_cast he
  · intro b _ h
    simp [hd _ _ (Ne.symm h)]
  simp

end SparseWH
