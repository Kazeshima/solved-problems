import PauliPeriod.Periods
import PauliPeriod.Bounds

/-! Dimension-independent conventions and a joint linear estimate. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V W : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
  [Fintype W] [DecidableEq W] [AddCommGroup W] [Module Bit W]
  {n k m j : ℕ} {U : Unitary V}

theorem ProjectivePauli.relabelled (t : ProjectivePauli U) (e : V ≃ₗ[Bit] W) :
    ProjectivePauli (relabel e U) := by
  obtain ⟨P,h,z,w,t⟩ := t
  refine ⟨relabel e P,relabel_mem e h,z,w,?_⟩
  ext i j : 1
  simp only [relabel_entry, Matrix.smul_apply,t]

theorem relabel_period (e : V ≃ₗ[Bit] W) :
    ProjectivePeriod m (relabel e U) ↔ ProjectivePeriod m U := by
  have t (r : ℕ) : ProjectivePauli ((relabel e U)^r) ↔ ProjectivePauli (U^r) := by
    rw [← map_pow]
    exact ⟨fun h => by simpa only [relabel_symm] using h.relabelled e.symm,
      fun h => h.relabelled e⟩
  simp only [ProjectivePeriod,t]

theorem projective_rotor {z : ℂ} (h : U.val = z • 1) (t : ProjectivePauli (rotor U)) :
    z^4 = 1 := by
  obtain ⟨a,_,e⟩ := t.square
  rw [← val_pow,rotorPowers,rotor,blockU_val] at e
  have s (b : Bit) : (rotorPair (U^2) b).val = a • 1 := by
    ext x y : 1
    have d := congrArg (fun A : Matrix (Bit × V) (Bit × V) ℂ => A (b,x) (b,y)) e
    simpa [blockMat_entry, Matrix.one_apply] using d
  have t : U^2 = (U^2)⁻¹ := by
    apply Subtype.ext
    have y := (s 0).trans (s 1).symm
    simpa [rotorPair] using y
  have r : U^4 = 1 := by
    rw [show 4 = 2*2 by decide,pow_mul,sq]
    exact (by conv_lhs => lhs;rw [t]
              exact inv_mul_cancel _)
  have g := congrArg Subtype.val r
  rw [val_pow,h,smul_pow,one_pow,val_one] at g
  exact scalar_one g

theorem rotor_large (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module Bit V] (k : ℕ) :
    ∃ U : Unitary (Bit × V), Level (Paulis _) (k+2) U ∧ ProjectivePeriod (k+1) U := by
  have p := Complex.isPrimitiveRoot_exp (2^(k+1+2)) (by positivity)
  generalize Complex.exp (2 * (Real.pi : ℂ) * Complex.I /
    (↑(2^(k+1+2) : ℕ) : ℂ)) = z at p
  let A : Unitary V := ⟨z • 1,root_scalar p.pow_eq_one (by positivity)⟩
  have c : A.val = z • 1 := rfl
  have h (r : ℕ) : ProjectivePauli ((rotor A)^(2^r)) ↔ z^(2^(r+2)) = 1 := by
    have d : (A^(2^r)).val = z^(2^r) • (1 : Matrix V V ℂ) := by
      rw [val_pow,c,smul_pow,one_pow]
    rw [rotorPowers,pow_add,pow_mul]
    exact ⟨projective_rotor d,fun e => pauli_projective (rotor_pauli d e)⟩
  refine ⟨rotor A,level_succ.mpr ((rotor_iff _ c).mpr p.pow_eq_one),
    (h _).mpr p.pow_eq_one,fun r l g => ?_⟩
  exact p.pow_ne_one_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide) (by omega)) ((h r).mp g)

end
end PauliPeriod
