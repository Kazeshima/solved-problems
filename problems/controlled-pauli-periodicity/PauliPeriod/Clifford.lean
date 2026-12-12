import PauliPeriod.Sharp

/-! Known endpoints. The repeated conjugations of Anderson and Weippert
and the Clifford criterion of Xu and Wang, using discrete Pauli phases. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {U : Unitary V} {k m : ℕ}

theorem rotor_necessary (h : Stage (Paulis _) m (rotor U)) : U^(2^m) ∈ Paulis V := by
  induction m generalizing U with
  | zero =>
    rw [pow_zero,pow_one]
    exact block_pauli h 0
  | succ m ih =>
    rw [rotor,block_stage] at h
    have d := h 1 (Paulis _).one_mem 1
    have e : derivativeBlocks (rotorPair U) 1 1 = rotorPair (U^2) := by
      funext i
      rcases bit_cases i with rfl|rfl <;> simp [derivativeBlocks,rotorPair,sq]
    rw [e] at d
    rw [pow_succ',pow_mul]
    exact ih d

theorem period_necessary (h : Stage (Paulis _) (m+1) (ctrl U)) : U^(2^m) ∈ Paulis V := by
  rw [ctrl_def,block_stage] at h
  have d := h 1 (Paulis _).one_mem 1
  have e : derivativeBlocks (fun c => if c = 0 then 1 else U) 1 1 = rotorPair U⁻¹ := by
    funext i
    rcases bit_cases i with rfl|rfl <;> simp [derivativeBlocks,rotorPair]
  rw [e] at d
  have t := rotor_necessary (U := U⁻¹) d
  rw [inv_pow] at t
  exact (Paulis _).inv_mem_iff.mp t

omit [Module Bit V] in
theorem clifford_powers (h : Stage (Paulis _) 1 U) (t : ℕ) :
    Stage (Paulis _) 1 (U^t) := by
  induction t with
  | zero => rw [pow_zero]; exact pauli_up (Paulis _).one_mem
  | succ t ih => rw [pow_succ]; exact ih.right_clifford h

omit [Module Bit V] in
theorem clifford_invpow (h : Stage (Paulis _) 1 U) (p : U^(2^m) ∈ Paulis V) :
    Stage (Paulis _) 1 U⁻¹ := by
  let t := 2^m-1
  have g : U⁻¹ = U^t * (U^(2^m))⁻¹ := by
    apply mul_left_cancel (a := U)
    rw [mul_inv_cancel,← mul_assoc,← pow_succ',show t+1 = 2^m from Nat.sub_add_cancel (Nat.one_le_of_lt (by positivity)),
      mul_inv_cancel]
  rw [g]
  exact (clifford_powers h t).right ((Paulis _).inv_mem p)

theorem clifford_control (h : Stage (Paulis _) 1 U) (p : U^(2^m) ∈ Paulis V) :
    Stage (Paulis _) (m+1) (ctrl U) := by
  induction m generalizing U with
  | zero =>
    rw [pow_zero,pow_one] at p
    exact controlled_pauli p
  | succ m ih =>
    rw [ctrl_def,block_stage]
    intro P hp b
    rcases bit_cases b with rfl|rfl
    · rw [same_branch]
      exact anti_left hp ((controlled_pauli (stage_succ.mp h P hp)).mono (by omega))
    · have a := clifford_invpow h p
      rw [pow_succ',pow_mul] at p
      have u := ih (clifford_powers h 2) p
      have e : blockU (derivativeBlocks (fun c => if c = 0 then 1 else U) P 1) =
          anti P * (ctrl (U^2) * tensorI U⁻¹ * ctrl P) := by
        rw [anti,tensorI,ctrl_def,ctrl_def,← map_mul,← map_mul,← map_mul]
        congr 1
        funext i
        rcases bit_cases i with rfl|rfl <;> simp [derivativeBlocks,sq]
      rw [e]
      exact anti_left hp ((u.right_clifford (tensor_stage a)).right_clifford (controlled_pauli hp))

theorem clifford_rule (h : Level (Paulis _) 2 U) (p : Period (Paulis _) (m+1) U) :
    ExactLevel (Paulis _) (m+3) (ctrl U) := by
  refine ⟨level_succ.mpr (clifford_control h.2 p.1),fun e => ?_⟩
  exact p.2 m (by omega) (period_necessary e.2)

theorem period_examples (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module Bit V] (k m : ℕ) : ∃ U : Unitary V,
      Level (Paulis _) (k+2) U ∧ Period (Paulis _) m U ∧
        ExactLevel (Paulis _) (m+2) (ctrl U) := by
  cases m with
  | zero =>
    obtain ⟨U,e,t⟩ := sharp_zero V
    have h := e.1
    rw [pow_zero,pow_one] at h
    exact ⟨U,level_succ.mpr (pauli_up h),e,t⟩
  | succ m =>
    obtain ⟨U,h,e⟩ := raw_unbounded V 2 (m+1) (by decide)
    exact ⟨U,h.mono (by omega),e,clifford_rule h e⟩

end
end PauliPeriod
