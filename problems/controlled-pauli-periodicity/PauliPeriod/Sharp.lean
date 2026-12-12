import PauliPeriod.PeriodOne
import PauliPeriod.Tables

/-! The period-zero endpoint and arbitrary literal periods at every
exact level on any positive number of qubits. -/

namespace PauliPeriod

noncomputable section

open Complex Matrix

theorem sharp_zero (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module Bit V] : ∃ U : Unitary V, Period (Paulis _) 0 U ∧
      ExactLevel (Paulis _) 2 (ctrl U) := by
  let U : Unitary V := ⟨I • 1,root_scalar I_pow_four (by decide)⟩
  have u : U.val = I • 1 := rfl
  have h := phase_pauli u I_pow_four
  refine ⟨U,⟨by simpa using h, by simp⟩,level_succ.mpr (controlled_pauli h),?_⟩
  rw [show 2-1 = 0+1 by decide, level_succ,stage_zero]
  intro q
  obtain ⟨c,_,e⟩ := pauli_square q
  rw [← val_pow,← map_pow,ctrl_def,blockU_val] at e
  have s (b : Bit) := congrArg (fun A : Matrix (Bit × V) (Bit × V) ℂ => A (b,0) (b,0)) e
  have t := s 0
  have r := s 1
  simp [blockMat_entry] at t
  simp [blockMat_entry,val_pow,u,smul_pow] at r
  have a : (1 : ℂ) = -1 := t.trans r.symm
  norm_num at a

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]

omit [Module Bit V] in
theorem scalar_extend {U W : Unitary V} {z : ℂ} {m k : ℕ}
    (h : ExactLevel (Paulis _) (k+3) U) (t : Period (Paulis _) 1 U)
    (w : W.val = z • 1) (nz : z ≠ 0) (p : Period (Paulis _) (m+2) W) :
    ExactLevel (Paulis _) (k+3) (W*U) ∧ Period (Paulis _) (m+2) (W*U) := by
  have g : Proportional (W*U).val U.val :=
    ⟨z,nz,by rw [val_mul,w,Matrix.smul_mul,one_mul]⟩
  have e (j : ℕ) : (W*U)^(2^(j+1)) ∈ Paulis V ↔ W^(2^(j+1)) ∈ Paulis V := by
    have d : U^(2^(j+1)) ∈ Paulis V := by
      rw [pow_succ',pow_mul]
      exact (Paulis _).pow_mem t.1 _
    rw [(show Commute W U from rotor_central w U).mul_pow]
    constructor
    · intro a
      simpa only [mul_inv_cancel_right] using (Paulis _).mul_mem a ((Paulis _).inv_mem d)
    · exact fun a => (Paulis _).mul_mem a d
  constructor
  · have H : Stage (Paulis _) (k+2) U ∧ ¬ Stage (Paulis _) (k+1) U :=
      ⟨h.1.2,fun b => h.2 ⟨by omega,b⟩⟩
    exact ⟨⟨by omega,g.same_stage.mpr H.1⟩,fun b => H.2 (g.same_stage.mp b.2)⟩
  · rw [period_succ,e,e]
    exact period_succ.mp p

theorem exact_raw (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module Bit V] (k m : ℕ) :
    ∃ U : Unitary (Bit × V), ExactLevel (Paulis _) (k+3) U ∧ Period (Paulis _) (m+2) U := by
  obtain ⟨U,h,t,_⟩ := sharp_one V (k+1)
  have p := isPrimitiveRoot_exp (2^(m+2+2)) (by positivity)
  generalize exp (2 * (Real.pi : ℂ) * I / (↑(2^(m+2+2) : ℕ) : ℂ)) = z at p
  let W : Unitary (Bit × V) := ⟨z • 1,root_scalar p.pow_eq_one (by positivity)⟩
  have e (r : ℕ) : W^(2^r) ∈ Paulis _ ↔ z^(2^(r+2)) = 1 := by
    have d : (W^(2^r)).val = z^(2^r) • (1 : Matrix (Bit × V) (Bit × V) ℂ) := by
      rw [val_pow,show W.val = z • 1 from rfl,smul_pow,one_pow]
    rw [scalar_pauli_iff d,pow_add,pow_mul]
    rfl
  refine ⟨W*U,scalar_extend h t (z := z) rfl (p.ne_zero (by positivity))
    ⟨(e _).mpr p.pow_eq_one,fun r l a => ?_⟩⟩
  exact p.pow_ne_one_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide) (by omega)) ((e r).mp a)

end
end PauliPeriod
