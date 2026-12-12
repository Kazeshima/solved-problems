import PauliPeriod.Cutoff

/-! A controlled gate has first column e₀ and so admits a linear inverse
transfer transform with its phase fixed. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] [DecidableEq V]

def weight (i v : V) := phase (if dualize V v i = 0 then 0 else 1)

omit [DecidableEq V] in
theorem weight_sq (i v : V) : weight i v * weight i v = signBit (dualize V v i) := by
  unfold weight
  rcases bit_cases (dualize V v i) with e|e
  · rw [e,if_pos rfl,phase_zero,signBit_zero,one_mul]
  · rw [e,if_neg one_ne_zero,signBit_one,← sq]
    rw [show phase 1 = Complex.I from pow_one _,Complex.I_sq]

theorem read_column (A : Matrix V V ℂ) (i : V) :
    (∑ v, (A*(axisU i (dualize V v)).val).trace * weight i v) =
      (Fintype.card V : ℂ) * A i 0 := by
  have t (v : V) : (A*(axisU i (dualize V v)).val).trace * weight i v =
      ∑ x, A x (x+i) * signBit (dualize V v (x+i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, axisU_entry, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, phase_add,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_add,signBit_add,mul_assoc]
    exact congrArg (A x (x+i) * ·) (by rw [mul_assoc]; exact congrArg (signBit (dualize V v x) * ·) (weight_sq i v))
  have eq (x : V) : x+i = 0 ↔ x = i :=
    ⟨fun h => add_right_cancel (h.trans (twice i).symm),fun h => by rw [h,twice]⟩
  simp only [t]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sign_sum,eq,mul_ite,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,twice]
  exact mul_comm _ _

def readEntry (T : Test V → ℂ) (i j : V) :=
  (∑ v, T (j,0,i,v) * weight i v) / (Fintype.card V : ℂ)

theorem read_ptm {W : Unitary V} (h : ∀ i, W⁻¹.val i 0 = if i = 0 then 1 else 0)
    (i j : V) : readEntry (ptm W) i j = W.val i j := by
  have t : (W * axisU j (dualize V 0) * W⁻¹).val i 0 = W.val i j := by
    rw [val_mul,Matrix.mul_apply]
    simp only [h,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte,mul_one]
    simp [val_mul,Matrix.mul_apply,axisU_entry,twicePhase_zero]
  rw [readEntry, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card V : ℂ) ≠ 0),
    mul_comm (W.val i j), ← t]
  exact read_column (W * axisU j (dualize V 0) * W⁻¹).val i

def recover (T : Test (Bit × V) → ℂ) : Matrix V V ℂ :=
  Matrix.of fun i j => readEntry T (1,i) (1,j)

theorem recover_ctrl (U : Unitary V) : recover (ptm (ctrl U)) = U.val := by
  have g : ∀ i, (ctrl U)⁻¹.val i 0 = if i = 0 then 1 else 0 := by
    rintro ⟨b,i⟩
    rcases bit_cases b with rfl|rfl <;>
      simp [← map_inv,ctrl_def,blockU_val,blockMat_entry, Matrix.one_apply,Prod.mk_eq_zero]
  ext i j : 1
  change readEntry (ptm (ctrl U)) (1,i) (1,j) = _
  rw [read_ptm g]
  simp [ctrl_def,blockU_val,blockMat_entry]

end
end PauliPeriod
