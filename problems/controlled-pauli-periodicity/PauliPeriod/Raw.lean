import PauliPeriod.Galois
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Literal Pauli periodicity has no maximum, even for one-qubit Cliffords. -/

namespace PauliPeriod

noncomputable section

open Complex Matrix

theorem fourth_root {z : ℂ} (h : z^4 = 1) : ∃ t : Phase, phase t = z := by
  rw [show 4 = 2*2 by decide,pow_mul] at h
  rcases sq_eq_one_iff.mp h with e|e
  · rcases sq_eq_one_iff.mp e with rfl|rfl
    · exact ⟨0,phase_zero⟩
    · exact ⟨2,I_sq⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans I_sq.symm) with rfl|rfl
    · exact ⟨1,pow_one I⟩
    · exact ⟨3,I_pow_three⟩

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]

theorem pauli_four {P : Unitary V} (h : P ∈ Paulis V) : P^4 = 1 := by
  obtain ⟨c,hc,e⟩ := pauli_square h
  apply Subtype.ext
  rw [val_pow,show 4 = 2*2 by decide,pow_mul,e,smul_pow,hc,one_smul,one_pow,val_one]

omit [Module Bit V] in
theorem phase_pauli {U : Unitary V} {z : ℂ} (h : U.val = z • 1) (e : z^4 = 1) :
    U ∈ Paulis V := by
  obtain ⟨t,rfl⟩ := fourth_root e
  refine ⟨⟨1,fun _ => t⟩,⟨⟨0,fun _ => (add_zero _).symm⟩,aff_const _⟩,?_⟩
  apply Subtype.ext
  rw [h]
  ext i j : 1
  simp [reprMon_val,Mon.entry,Matrix.one_apply]

theorem scalar_pauli_iff {U : Unitary V} {z : ℂ} (h : U.val = z • 1) :
    U ∈ Paulis V ↔ z^4 = 1 := by
  refine ⟨fun e => ?_,phase_pauli h⟩
  have w := congrArg Subtype.val (pauli_four e)
  rw [val_pow,h,smul_pow,one_pow,val_one] at w
  exact scalar_one w

omit [Module Bit V] in
theorem scalar_clifford {U : Unitary V} {z : ℂ} (h : U.val = z • 1) :
    Stage (Paulis _) 1 U := by
  intro P hp
  have e : U*P = P*U := by
    apply Subtype.ext
    rw [val_mul,val_mul,h,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  rw [e,mul_inv_cancel_right]
  exact hp

omit [AddCommGroup V] [Module Bit V] in
theorem root_scalar {z : ℂ} {n : ℕ} (h : z^n = 1) (hn : n ≠ 0) :
    z • (1 : Matrix V V ℂ) ∈ Unitary V := by
  rw [Matrix.mem_unitaryGroup_iff,star_smul,star_one, Matrix.smul_mul, Matrix.mul_smul,
    one_mul,smul_smul,star_def,mul_conj,normSq_eq_norm_sq,norm_eq_one_of_pow_eq_one h hn]
  simp

theorem raw_unbounded (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module Bit V] (k m : ℕ) (l : 2 ≤ k) :
    ∃ U : Unitary V, Level (Paulis _) k U ∧ Period (Paulis _) m U := by
  have p := isPrimitiveRoot_exp (2^(m+2)) (by positivity)
  generalize exp (2 * (Real.pi : ℂ) * I / (↑(2^(m+2) : ℕ) : ℂ)) = z at p
  let U : Unitary V := ⟨z • 1,root_scalar p.pow_eq_one (by positivity)⟩
  have e (r : ℕ) : U^(2^r) ∈ Paulis V ↔ z^(2^(r+2)) = 1 := by
    have d : (U^(2^r)).val = z^(2^r) • (1 : Matrix V V ℂ) := by
      rw [val_pow,show U.val = z • 1 from rfl,smul_pow,one_pow]
    rw [scalar_pauli_iff d, pow_add,pow_mul]
    rfl
  refine ⟨U,Level.mono (k := 2) (level_succ.mpr (scalar_clifford (z := z) rfl)) l,
    (e m).mpr p.pow_eq_one,fun r h t => ?_⟩
  exact p.pow_ne_one_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide) (by omega)) ((e r).mp t)

end
end PauliPeriod
