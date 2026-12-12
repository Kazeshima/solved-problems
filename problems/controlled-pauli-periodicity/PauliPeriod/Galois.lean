import PauliPeriod.Centralizer
import PauliPeriod.Orbits

/-! Galois rigidity up to phase at every level, with explicit exponent. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {σ : RingAut ℂ}

omit [Fintype V] in
theorem scalar_inj [Nonempty V] {a b : ℂ}
    (h : a • (1 : Matrix V V ℂ) = b • 1) : a = b := by
  obtain ⟨i⟩ := ‹Nonempty V›
  simpa using congrArg (fun M : Matrix V V ℂ => M i i) h

omit [Fintype V] in
theorem scalar_one [Nonempty V] {a : ℂ} (h : a • (1 : Matrix V V ℂ) = 1) :
    a = 1 := scalar_inj (h.trans (one_smul _ _).symm)

theorem scalar_multiple_eq [Nonempty V] {A : Matrix V V ℂ} (h : IsUnit A)
    {a : ℂ} (e : a • A = A) : a = 1 := by
  apply scalar_one (V := V)
  apply h.mul_right_cancel
  rw [Matrix.smul_mul,one_mul,e]

theorem act_double [Nonempty V] {A : Matrix V V ℂ} (h : A^2 = 1)
    (e : Proportional (actMat σ A) A) : actMat (σ^2) A = A := by
  obtain ⟨z,_,e⟩ := e
  have t := congrArg (actMat σ) h
  rw [map_pow,map_one,e,smul_pow,h] at t
  have s := scalar_one t
  have w : σ z = z := by
    rcases sq_eq_one_iff.mp s with rfl | rfl <;> simp
  rw [sq,act_mul,e,act_smul,e,w,smul_smul,← sq,s,one_smul]

theorem aut_fix {x : ℂ} (h : σ x = x) (t : ℕ) : (σ^t) x = x := by
  rw [aut_iter]
  exact Function.iterate_fixed h _

theorem val_mul (A B : Unitary V) : (A*B).val = A.val * B.val := rfl
theorem val_one : (1 : Unitary V).val = 1 := rfl

theorem val_pow (A : Unitary V) (n : ℕ) : (A^n).val = A.val^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,val_mul,ih,pow_succ]

theorem val_unit (A : Unitary V) : IsUnit A.val := (unitary.toUnits A).isUnit

theorem val_cancel (A : Unitary V) : A⁻¹.val * A.val = 1 := by
  rw [← val_mul,inv_mul_cancel,val_one]

theorem square_conjugate {G : Type} [Group G] {P : G} (h : P^2 = 1) (U : G) :
    (U*P*U⁻¹)^2 = 1 := by
  rw [show (U*P*U⁻¹)^2 = U*P^2*U⁻¹ by simp only [sq]; group,h,mul_one,mul_inv_cancel]

variable [AddCommGroup V] [Module Bit V]

omit [Module Bit V] in
theorem act_pauli (h : σ Complex.I = Complex.I) {P : Unitary V} (e : P ∈ Paulis V) :
    actMat σ P.val = P.val := by
  obtain ⟨a,_,rfl⟩ := e
  ext i j : 1
  simp [act_entry,reprMon_val,Mon.entry,apply_ite σ,phase,h]

theorem action_from_axes (U : Unitary V) (hi : σ Complex.I = Complex.I)
    (h : ∀ v l, actMat σ (U * axisU v l * U⁻¹).val = (U * axisU v l * U⁻¹).val) :
    Proportional (actMat σ U.val) U.val := by
  apply proportional_from_conjugates (A' := actMat σ U⁻¹.val) (B' := U⁻¹.val)
  · rw [← map_mul,val_cancel,map_one]
  · exact val_cancel _
  · intro v l
    have e := h v l
    rw [val_mul,val_mul,map_mul,map_mul,act_pauli hi (axisU_mem _ _)] at e
    exact e

theorem hierarchy_action {k : ℕ} (hi : σ Complex.I = Complex.I)
    {U : Unitary V} (h : Stage (Paulis _) (k+1) U) :
    Proportional (actMat (σ^(2^k)) U.val) U.val := by
  induction k generalizing U with
  | zero =>
    simp only [pow_zero,pow_one]
    apply action_from_axes _ hi
    intro v l
    exact act_pauli hi (stage_succ.mp h _ (axisU_mem _ _))
  | succ k ih =>
    apply action_from_axes _ (aut_fix hi _)
    intro v l
    rw [pow_succ,pow_mul]
    apply act_double _ (ih (stage_succ.mp h _ (axisU_mem _ _)))
    rw [← val_pow,square_conjugate (axisU_inv _ _),val_one]

end
end PauliPeriod
