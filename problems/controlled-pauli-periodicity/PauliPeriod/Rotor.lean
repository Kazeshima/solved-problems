import PauliPeriod.Square
import PauliPeriod.Raw
import Mathlib.Tactic.LinearCombination

/-! A one-wire family, tensored with any number of idle wires, attains
the jump bound when the target has Pauli periodicity one. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {U : Unitary V} {z : ℂ}

def rotorPair (U : Unitary V) (b : Bit) := if b = 0 then U else U⁻¹
def rotor (U : Unitary V) := blockU (rotorPair U)

omit [AddCommGroup V] [Module Bit V] in
theorem rotorPowers (U : Unitary V) (r : ℕ) : rotor U ^ r = rotor (U^r) := by
  rw [rotor,← map_pow, rotor]
  congr 1
  funext b
  rcases bit_cases b with rfl|rfl <;> simp [rotorPair,inv_pow]

omit [AddCommGroup V] [Module Bit V] in
theorem rotor_central (c : U.val = z • 1) (P : Unitary V) : U*P = P*U := by
  apply Subtype.ext
  rw [val_mul,val_mul,c,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

omit [Module Bit V] in
theorem rotor_pauli (c : U.val = z • 1) (h : z^4 = 1) :
    rotor U ∈ Paulis (Bit × V) := by
  obtain ⟨t,rt⟩ := fourth_root h
  have E : U = reprMon ⟨1,fun _ => t⟩ := by
    apply Subtype.ext
    rw [c]
    ext i j : 1
    simp [reprMon_val,Mon.entry,rt,Matrix.one_apply]
  subst U
  let β := fun x : Bit => if x = 0 then t else -t
  have a : Aff β := by
    intro b x y
    rcases bit_cases b with rfl|rfl <;> rcases bit_cases x with rfl|rfl <;>
      rcases bit_cases y with rfl|rfl <;> simp [inc,β]
    · have e := double_phase t
      linear_combination -e
    · have e := double_phase t
      linear_combination e
  have d : rotor (reprMon (V := V) ⟨1,fun _ => t⟩) = charU V β := by
    apply Subtype.ext
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
      simp [rotor,rotorPair,blockU_val,blockMat_entry,charU, ← map_inv,
        reprMon_val, Mon.entry,β]
  rw [d]
  exact char_mem a

omit [AddCommGroup V] [Module Bit V] in
theorem rotor_same (c : U.val = z • 1) (P : Unitary V) :
    blockU (derivativeBlocks (rotorPair U) P 0) = tensorI P := by
  unfold tensorI
  congr 1
  funext b
  have u := rotor_central c P
  have v : U⁻¹ * P = P * U⁻¹ := by
    apply mul_right_cancel (b := U)
    rw [mul_assoc, ← u,inv_mul_cancel_left,inv_mul_cancel_right]
  rcases bit_cases b with rfl|rfl <;> simp [derivativeBlocks,rotorPair,u,v]

omit [AddCommGroup V] [Module Bit V] in
theorem rotor_other (c : U.val = z • 1) (P : Unitary V) :
    blockU (derivativeBlocks (rotorPair U) P 1) = rotor (U^2) * tensorI P := by
  rw [tensorI,rotor,← map_mul]
  congr 1
  funext b
  have u := rotor_central c P
  have v : U⁻¹ * P = P * U⁻¹ := by
    apply mul_right_cancel (b := U)
    rw [mul_assoc, ← u,inv_mul_cancel_left,inv_mul_cancel_right]
  rcases bit_cases b with rfl|rfl <;>
    simp [derivativeBlocks,rotorPair,sq,u,v,mul_assoc] <;> simp only [← mul_assoc,u,v]

theorem rotor_step {k : ℕ} (c : U.val = z • 1) :
    Stage (Paulis _) (k+1) (rotor U) ↔ Stage (Paulis _) k (rotor (U^2)) := by
  rw [rotor,block_stage]
  constructor
  · intro h
    have e := h 1 (Paulis _).one_mem 1
    rw [rotor_other c] at e
    have o : tensorI (1 : Unitary V) = 1 := map_one blockU
    simpa only [o,mul_one] using e
  · intro h P hp b
    rcases bit_cases b with rfl|rfl
    · rw [rotor_same c]
      exact pauli_up (tensor_mem hp)
    · rw [rotor_other c]
      exact h.right (tensor_mem hp)

theorem rotor_iff (k : ℕ) (c : U.val = z • 1) :
    Stage (Paulis _) k (rotor U) ↔ z^(2^(k+2)) = 1 := by
  induction k generalizing U z with
  | zero =>
    rw [stage_zero]
    constructor
    · intro h
      have g := block_pauli h 0
      exact (scalar_pauli_iff c).mp g
    · exact rotor_pauli c
  | succ k ih =>
    rw [rotor_step c, ih (U := U^2) (z := z^2) (by rw [val_pow,c,smul_pow,one_pow]),
      ← pow_mul,← pow_succ']

end
end PauliPeriod
