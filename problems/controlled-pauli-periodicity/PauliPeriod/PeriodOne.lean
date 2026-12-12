import PauliPeriod.Rotor

/-! Exact-level targets with Pauli period one on every positive qubit count. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]

theorem flip_inverts (U : Unitary V) :
    flipU V 1 * rotor U = (rotor U)⁻¹ * flipU V 1 := by
  rw [rotor,flip_block,← map_inv]
  congr 2
  funext b
  rcases bit_cases b with rfl|rfl <;> simp [rotorPair]

theorem flip_inv (V : Type) [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module Bit V] : (flipU V 1)⁻¹ = flipU V 1 := by
  rw [flipU,← map_inv,← map_inv,translate_inv]

theorem rotor_flip_square (U : Unitary V) : (rotor U * flipU V 1)^2 = 1 := by
  rw [sq,mul_assoc,← mul_assoc (flipU V 1),flip_inverts,← mul_assoc,
    ← mul_assoc,mul_inv_cancel,one_mul]
  exact (by simpa only [flip_inv] using inv_mul_cancel (flipU V 1))

theorem rotor_flip_stage (U : Unitary V) (k : ℕ) :
    Stage (Paulis _) k (rotor U * flipU V 1) ↔ Stage (Paulis _) k (rotor U) := by
  refine ⟨fun h => ?_,fun h => h.right (flip_mem 1)⟩
  simpa only [mul_inv_cancel_right] using h.right ((Paulis _).inv_mem (flip_mem 1))

theorem sharp_one (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (k : ℕ) : ∃ U : Unitary (Bit × V),
      ExactLevel (Paulis _) (k+2) U ∧ Period (Paulis _) 1 U ∧
        ExactLevel (Paulis _) (k+3) (ctrl U) := by
  have p := Complex.isPrimitiveRoot_exp (2^(k+1+2)) (by positivity)
  generalize Complex.exp (2 * (Real.pi : ℂ) * Complex.I /
    (↑(2^(k+1+2) : ℕ) : ℂ)) = z at p
  let A : Unitary V := ⟨z • 1,root_scalar p.pow_eq_one (by positivity)⟩
  have c : A.val = z • 1 := rfl
  let U := rotor A * flipU V 1
  have h : ExactLevel (Paulis _) (k+2) U := by
    change Level (Paulis _) (k+2) (rotor A * flipU V 1) ∧
      ¬ Level (Paulis _) (k+1) (rotor A * flipU V 1)
    rw [level_succ,level_succ,rotor_flip_stage,rotor_flip_stage,rotor_iff _ c,rotor_iff _ c]
    exact ⟨p.pow_eq_one,p.pow_ne_one_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩
  have s : U^2 ∈ Paulis (Bit × V) := by
    rw [show U^2 = 1 from rotor_flip_square A]
    exact (Paulis _).one_mem
  refine ⟨U,h,?_,exact_controlled_square h s⟩
  rw [period_succ,pow_zero,pow_one,pow_one]
  exact ⟨s,fun v => h.2 (level_succ.mpr (pauli_up v))⟩

end
end PauliPeriod
