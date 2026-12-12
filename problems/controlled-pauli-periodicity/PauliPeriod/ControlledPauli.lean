import PauliPeriod.BlockTest

/-! Controlling a Pauli with its prescribed fourth-root phase is Clifford. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [AddCommGroup V] [Module Bit V]

def switchedPhase (s : V → Phase) (p : Bit × V) := if p.1 = 0 then 0 else s p.2

omit [Module Bit V] in
theorem switched_const {d : Phase} (h : d+d = 0) :
    Aff (switchedPhase (fun _ : V => d)) := by
  apply aff_additive
  rintro ⟨c,x⟩ ⟨b,y⟩
  rcases bit_cases c with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [switchedPhase,h]

theorem switch_phase {s : V → Phase} (h : Aff s) : Quad (switchedPhase s) := by
  rintro ⟨b,v⟩
  rcases bit_cases b with rfl|rfl
  · have e : inc (switchedPhase s) (0,v) =
        switchedPhase (fun _ : V => inc s v 0) := by
      funext ⟨c,x⟩
      rcases bit_cases c with rfl|rfl
      · simp [inc,switchedPhase]
      · simpa [inc,switchedPhase] using h v x 0
    rw [e]
    exact switched_const (h.increment_twice v)
  · let d := -(s 0 + s 0 + inc s v 0)
    have t : d+d = 0 := by
      unfold d
      rw [← neg_add,add_add_add_comm (s 0+s 0),double_phase,h.increment_twice,
        zero_add,neg_zero]
    have e : inc (switchedPhase s) (1,v) =
        fun x => s (x.2+v) + switchedPhase (fun _ => d) x := by
      funext ⟨c,x⟩
      rcases bit_cases c with rfl|rfl
      · simp [inc,switchedPhase]
      · change (if (1 : Bit)+1 = 0 then 0 else s (x+v)) -
          (if (1 : Bit) = 0 then 0 else s x) =
          s (x+v) + if (1 : Bit) = 0 then 0 else d
        simp only [cancel,one_ne_zero,↓reduceIte,d,h.step x v,← h.double_constant x]
        abel
    rw [e]
    exact (h.comp (aff_id.snd.add (aff_const v))).add (switched_const t)

variable [Fintype V] [DecidableEq V]

omit [AddCommGroup V] [Module Bit V] in
theorem control_repr (a : Mon V) :
    ctrl (reprMon a) = reprMon ⟨control a.p,switchedPhase a.s⟩ := by
  apply Subtype.ext
  ext ⟨c,i⟩ ⟨d,j⟩ : 1
  rcases bit_cases c with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;>
    simp [ctrl_def,blockU_val,blockMat_entry,reprMon_val,Mon.entry,control,
      block_apply,Matrix.one_apply,switchedPhase]

theorem controlled_pauli {P : Unitary V} (h : P ∈ Paulis V) :
    Stage (Paulis _) 1 (ctrl P) := by
  obtain ⟨a,⟨⟨v,hv⟩,s⟩,rfl⟩ := h
  have t : a.p = translate v := Equiv.ext hv
  rw [control_repr,stage_unitary]
  refine mon_clifford (a := ⟨control a.p,switchedPhase a.s⟩) ?_ (switch_phase s)
  change Aff (fun x => control a.p x)
  rw [t]
  exact aff_of_clifford (control_translation v)

def anti (P : Unitary V) := blockU (fun c => if c = 0 then P else 1)

theorem anti_flip (P : Unitary V) : anti P = flipU V 1 * ctrl P * (flipU V 1)⁻¹ := by
  rw [ctrl_def,flip_block,mul_inv_cancel_right]
  unfold anti
  congr 1
  funext c
  rcases bit_cases c with rfl|rfl <;> simp

theorem anti_pauli {P : Unitary V} (h : P ∈ Paulis V) :
    Stage (Paulis _) 1 (anti P) := by
  rw [anti_flip]
  exact (controlled_pauli h).conj (pauli_up (flip_mem _)) (pauli_up ((Paulis _).inv_mem (flip_mem _)))

omit [AddCommGroup V] [Module Bit V] in
theorem anti_inv (P : Unitary V) : (anti P)⁻¹ = anti P⁻¹ := by
  unfold anti
  rw [← map_inv]
  congr 1
  funext c
  split <;> simp [*]

end
end PauliPeriod
