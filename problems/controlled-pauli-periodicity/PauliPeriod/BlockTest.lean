import PauliPeriod.ControlBit

/-! A recursive test for a block diagonal gate. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {F : Bit → Unitary V} {k : ℕ}

def derivativeBlocks (F : Bit → Unitary V) (M : Unitary V) (b c : Bit) :=
  F c * M * (F (c+b))⁻¹

theorem block_conjugate (F : Bit → Unitary V) (M : Unitary V) (b : Bit)
    (β : Bit → Phase) :
    blockU F * (tensorI M * flipU V b * charU V β) * (blockU F)⁻¹ =
      blockU (derivativeBlocks F M b) * flipU V b * charU V β := by
  rw [← map_inv,← mul_assoc,← mul_assoc,mul_assoc _ (charU V β),char_block,
    ← mul_assoc, mul_assoc _ (flipU V b),flip_block,← mul_assoc,
    tensorI, ← map_mul, ← map_mul]
  rfl

theorem block_stage :
    Stage (Paulis _) (k+1) (blockU F) ↔
      ∀ M ∈ Paulis V, ∀ b, Stage (Paulis _) k (blockU (derivativeBlocks F M b)) := by
  rw [stage_succ]
  constructor
  · intro h M hm b
    have e := (Paulis (Bit × V)).mul_mem (tensor_mem hm) (flip_mem b)
    have t := (Paulis (Bit × V)).mul_mem e (char_mem (aff_const 0))
    have y := h _ t
    rw [block_conjugate] at y
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using
      (y.right ((Paulis _).inv_mem (char_mem (aff_const 0)))).right
        ((Paulis _).inv_mem (flip_mem b))
  · intro h P hp
    obtain ⟨M,b,β,m,g,rfl⟩ := factor_pauli hp
    rw [block_conjugate]
    exact ((h M m b).right (flip_mem b)).right (char_mem g)

theorem block_pauli (h : blockU F ∈ Paulis (Bit × V)) (c : Bit) : F c ∈ Paulis V := by
  obtain ⟨a,⟨⟨⟨b,v⟩,hv⟩,s⟩,e⟩ := h
  have E (i j : Bit × V) := congrArg (fun M : Unitary (Bit × V) => M.val i j) e
  have t : b = 0 := by
    by_contra g
    have l := E (b,v) (0,0)
    simp [blockU_val,blockMat_entry,reprMon_val,Mon.entry,hv,g] at l
    exact phase_ne _ l
  subst b
  refine ⟨⟨translate v,fun x => a.s (c,x)⟩,⟨⟨v,fun _ => rfl⟩,
    s.comp ((aff_const c).pair aff_id)⟩,?_⟩
  apply Subtype.ext
  ext i j : 1
  simpa [reprMon_val,Mon.entry,hv,translate_apply,blockU_val,blockMat_entry]
    using E (c,i) (c,j)

theorem block_pull (h : Stage (Paulis _) k (blockU F)) (c : Bit) :
    Stage (Paulis _) k (F c) := by
  induction k generalizing F with
  | zero => exact block_pauli h c
  | succ k ih =>
    rw [stage_succ]
    intro M hm
    simpa only [derivativeBlocks,add_zero] using ih (block_stage.mp h M hm 0)

theorem tensor_stage {U : Unitary V} (h : Stage (Paulis _) k U) :
    Stage (Paulis _) k (tensorI U) := by
  induction k generalizing U with
  | zero => exact tensor_mem h
  | succ k ih =>
    unfold tensorI
    rw [block_stage]
    exact fun M hm _ => ih (stage_succ.mp h M hm)

theorem control_pull {U : Unitary V} (h : Stage (Paulis _) (k+1) (ctrl U)) :
    Stage (Paulis _) k U := by
  rw [ctrl_def] at h
  have u := block_pull (block_stage.mp h 1 (Paulis V).one_mem 1) 1
  simpa [derivativeBlocks] using u

end
end PauliPeriod
