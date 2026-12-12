import PauliPeriod.ControlledPauli
import PauliPeriod.Galois

/-! The exact one-step jump for every target with Pauli square. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {P U : Unitary V} {k : ℕ}

theorem conjugate_square_pauli (h : P ∈ Paulis V) (U : Unitary V) :
    (U*P*U⁻¹)^2 ∈ Paulis V := by
  obtain ⟨z,_,e⟩ := pauli_square h
  have g : U*P^2 = P^2*U := by
    apply Subtype.ext
    rw [val_mul,val_mul,val_pow,e,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]
  rw [show (U*P*U⁻¹)^2 = U*P^2*U⁻¹ by simp only [sq]; group, g,mul_inv_cancel_right]
  exact (Paulis _).pow_mem h _

theorem anti_left (h : P ∈ Paulis V) {W : Unitary (Bit × V)}
    (e : Stage (Paulis _) (k+1) W) : Stage (Paulis _) (k+1) (anti P * W) := by
  apply e.left_clifford (anti_pauli h)
  rw [anti_inv]
  exact anti_pauli ((Paulis _).inv_mem h)

omit [AddCommGroup V] [Module Bit V] in
theorem same_branch (U P : Unitary V) :
    blockU (derivativeBlocks (fun c => if c = 0 then 1 else U) P 0) =
      anti P * ctrl (U*P*U⁻¹) := by
  rw [anti,ctrl_def,← map_mul]
  congr 1
  funext c
  rcases bit_cases c with rfl|rfl <;> simp [derivativeBlocks]

omit [AddCommGroup V] [Module Bit V] in
theorem other_branch (U P : Unitary V) :
    blockU (derivativeBlocks (fun c => if c = 0 then 1 else U) P 1) =
      anti (P*(U^2)⁻¹) * (tensorI U * ctrl P) := by
  rw [anti,ctrl_def,tensorI,← map_mul,← map_mul]
  congr 1
  funext c
  rcases bit_cases c with rfl|rfl <;> simp [derivativeBlocks,sq]
  group

theorem controlled_square (h : Stage (Paulis _) k U) (t : U^2 ∈ Paulis V) :
    Stage (Paulis _) (k+1) (ctrl U) := by
  induction k generalizing U with
  | zero => exact controlled_pauli h
  | succ k ih =>
    rw [ctrl_def,block_stage]
    intro P hp b
    rcases bit_cases b with rfl | rfl
    · rw [same_branch]
      exact anti_left hp (ih (stage_succ.mp h P hp) (conjugate_square_pauli hp U))
    · rw [other_branch]
      exact anti_left ((Paulis _).mul_mem hp ((Paulis _).inv_mem t))
        ((tensor_stage h).right_clifford (controlled_pauli hp))

theorem exact_controlled_square (h : ExactLevel (Paulis _) (k+2) U)
    (t : U^2 ∈ Paulis V) : ExactLevel (Paulis _) (k+3) (ctrl U) := by
  change Level (Paulis _) (k+2) U ∧ ¬ Level (Paulis _) (k+1) U at h
  change Level (Paulis _) (k+3) (ctrl U) ∧ ¬ Level (Paulis _) (k+2) (ctrl U)
  simp only [level_succ] at h ⊢
  exact ⟨controlled_square h.1 t,fun e => h.2 (control_pull e)⟩

end
end PauliPeriod
