import PauliPeriod.Reconstruct

/-! All finite-level gates up to global phase by a finite table and
one binary translation selecting a nonzero pivot. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
  {k : ℕ} {U : Unitary V}

theorem hierarchy_table (h : Stage (Paulis _) (k+1) U) :
    ∃ T : Table V (2^(k+2)), ptm U = decode T := by
  have t (i : Test V) : ∀ x ∈ (probe U i).val.charpoly.roots, x^(2^(k+2)) = 1 := by
    intro x e
    have q := (eigen_roots.mpr e).dyadic (k+2)
    rw [← val_pow,probe_power h i,val_one] at q
    have w : Eigen ((1 : ℂ) • (1 : Matrix V V ℂ)) (x^(2^(k+2))) := by rwa [one_smul]
    exact w.scalar
  have l (i : Test V) := root_list (M := 2^(k+2)) (by positivity)
    (roots_length _) (t i)
  refine ⟨fun i => Classical.choose (l i),?_⟩
  funext i
  rw [ptm,Matrix.trace_eq_sum_roots_charpoly]
  exact Classical.choose_spec (l i)

def shiftU (v : V) := axisU v 0

theorem shift_mem (v : V) : shiftU v ∈ Paulis V := axisU_mem _ _

theorem choose_pivot (U : Unitary V) : ∃ v : V, (shiftU v * U).val 0 0 ≠ 0 := by
  have h : ∃ v, U.val v 0 ≠ 0 := by
    by_contra! e
    have t := congrArg (fun A : Matrix V V ℂ => A 0 0) (val_cancel U)
    simp [Matrix.mul_apply,e] at t
  obtain ⟨v,g⟩ := h
  have q (x : V) : (0 : V) = x+v ↔ x = v :=
    ⟨fun e => add_right_cancel (e.symm.trans (twice v).symm),fun e => by rw [e,twice]⟩
  refine ⟨v,?_⟩
  simpa [shiftU,val_mul,Matrix.mul_apply,axisU_entry,q,twicePhase_zero,ite_mul] using g

def representative (v : V) (T : Table V (2^(k+2))) :=
  (shiftU v)⁻¹.val * canonical (decode T)

theorem finite_at_level (h : Stage (Paulis _) (k+1) U) :
    ∃ (v : V) (T : Table V (2^(k+2))),
      representative v T ∈ Unitary V ∧ Proportional (representative v T) U.val := by
  obtain ⟨v,a⟩ := choose_pivot U
  have t := h.left_clifford (pauli_up (shift_mem v))
    (pauli_up ((Paulis _).inv_mem (shift_mem v)))
  obtain ⟨T,e⟩ := hierarchy_table t
  obtain ⟨b,w⟩ := canonical_ptm _ a
  refine ⟨v,T,?_⟩
  rw [representative,← e]
  refine ⟨Submonoid.mul_mem _ (shiftU v)⁻¹.property b,?_⟩
  have g := (Proportional.refl (shiftU v)⁻¹.val).mul w
  rwa [← val_mul,inv_mul_cancel_left] at g

end
end PauliPeriod
