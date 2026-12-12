import PauliPeriod.Readout

/-! Recovering a general matrix up to a nonzero scalar from a transfer
matrix, provided a chosen pivot does not vanish. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]

def collectColumn (T : Test V → ℂ) (i j w : V) :=
  (∑ v, T (j,w,i,v) * weight i v) / (Fintype.card V : ℂ)

theorem collect_ptm (U : Unitary V) (i j w : V) :
    collectColumn (ptm U) i j w = (U * axisU j (dualize V w) * U⁻¹).val i 0 := by
  rw [collectColumn,div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card V : ℂ) ≠ 0),
    mul_comm ((U * axisU j (dualize V w) * U⁻¹).val i 0)]
  exact read_column (U * axisU j (dualize V w) * U⁻¹).val i

theorem collect_weighted (U : Unitary V) (i j w : V) :
    collectColumn (ptm U) i j w / weight j w =
      ∑ x, U.val i (x+j) * U⁻¹.val x 0 * signBit (dualize V w x) := by
  rw [collect_ptm,val_mul,Matrix.mul_apply,Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [div_eq_iff (show weight j w ≠ 0 from phase_ne _)]
  simp only [val_mul, Matrix.mul_apply, axisU_entry, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,phase_add]
  unfold weight signBit
  ring

def pivot (T : Test V → ℂ) : Matrix V V ℂ :=
  Matrix.of fun i j => (∑ w, collectColumn T i j w / weight j w) / (Fintype.card V : ℂ)

theorem pivot_ptm (U : Unitary V) : pivot (ptm U) = U⁻¹.val 0 0 • U.val := by
  ext i j : 1
  simp only [pivot,Matrix.of_apply,collect_weighted,Matrix.smul_apply,smul_eq_mul]
  rw [div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card V : ℂ) ≠ 0),
    Finset.sum_comm]
  simp only [← Finset.mul_sum,sign_sum,mul_ite,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,zero_add]
  rw [mul_comm (U.val i j)]

theorem pivot_norm (U : Unitary V) :
    (pivot (ptm U) 0 0).re = ‖U.val 0 0‖^2 := by
  rw [pivot_ptm,Matrix.smul_apply,smul_eq_mul,mul_comm]
  change (U.val 0 0 * starRingEnd ℂ (U.val 0 0)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def canonical (T : Test V → ℂ) :=
  (Real.sqrt (pivot T 0 0).re : ℂ)⁻¹ • pivot T

theorem canonical_ptm (U : Unitary V) (h : U.val 0 0 ≠ 0) :
    canonical (ptm U) ∈ Unitary V ∧ Proportional (canonical (ptm U)) U.val := by
  rw [canonical,pivot_norm,Real.sqrt_sq (norm_nonneg _),pivot_ptm,smul_smul]
  let z := (‖U.val 0 0‖ : ℂ)⁻¹ * U⁻¹.val 0 0
  have t : ‖z‖ = 1 := by
    change ‖(‖U.val 0 0‖ : ℂ)⁻¹ * starRingEnd ℂ (U.val 0 0)‖ = 1
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      Complex.norm_conj,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  refine ⟨?_,z,norm_ne_zero_iff.mp (by rw [t]; exact one_ne_zero),rfl⟩
  rw [Matrix.mem_unitaryGroup_iff]
  change (z • U.val) * star (z • U.val) = 1
  rw [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.mem_unitaryGroup_iff.mp U.property,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,t,one_pow,Complex.ofReal_one,one_smul]

end
end PauliPeriod
