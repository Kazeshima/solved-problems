import PauliPeriod.Blocks
import PauliPeriod.Signs
import PauliPeriod.Shear

/-! Any Pauli on the enlarged register factors into a repeated target
Pauli and two Pauli gates on the control wire. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]

def flipU (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (b : Bit) : Unitary (Bit × V) := reprMon (Mon.pure (translate (b,0)))

def charU (V : Type) [Fintype V] [DecidableEq V] (β : Bit → Phase) :
    Unitary (Bit × V) := reprMon ⟨1,fun x => β x.1⟩

theorem flip_mem (b : Bit) : flipU V b ∈ Paulis (Bit × V) :=
  ⟨_,(pure_pauli _).mpr ⟨(b,0),fun _ => rfl⟩,rfl⟩

omit [Module Bit V] in
theorem char_mem {β : Bit → Phase} (h : Aff β) : charU V β ∈ Paulis (Bit × V) :=
  ⟨⟨1,fun x => β x.1⟩,⟨⟨0,fun _ => (add_zero _).symm⟩,h.comp aff_id.fst⟩,rfl⟩

theorem flip_block (b : Bit) (F : Bit → Unitary V) :
    flipU V b * blockU F = blockU (fun c => F (c+b)) * flipU V b := by
  apply Subtype.ext
  ext ⟨c,i⟩ ⟨d,j⟩ : 1
  have t (a : Bit) : c = a+b ↔ c+b = a :=
    ⟨fun g => by rw [g,cancel₂],fun g => by rw [← g,cancel₂]⟩
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply,Fintype.sum_prod_type,
    flipU,reprMon_val, Mon.entry, Mon.pure_p,Mon.pure_s,phase_zero,
    translate_apply,Prod.mk_add_mk,add_zero,Prod.mk.injEq, blockU_val,blockMat_entry,
    t, ite_mul, mul_ite,zero_mul,mul_zero,one_mul,mul_one]
  rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;>
    simp [Fintype.sum_ite_eq,Fintype.sum_ite_eq', ite_and, Finset.sum_ite_irrel]

omit [AddCommGroup V] [Module Bit V] in
theorem char_block (β : Bit → Phase) (F : Bit → Unitary V) :
    charU V β * blockU F = blockU F * charU V β := by
  apply Subtype.ext
  ext ⟨c,i⟩ ⟨d,j⟩ : 1
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, charU,reprMon_val,Mon.entry,
    Equiv.Perm.one_apply,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  by_cases e : c = d <;> simp [blockU_val,blockMat_entry,e,mul_comm]

def repeated (a : Mon V) : Mon (Bit × V) := ⟨blocks (fun _ => a.p),fun x => a.s x.2⟩

omit [AddCommGroup V] [Module Bit V] in
theorem tensor_repr (a : Mon V) : tensorI (reprMon a) = reprMon (repeated a) := by
  apply Subtype.ext
  ext ⟨c,i⟩ ⟨d,j⟩ : 1
  simp [tensorI,blockU_val,blockMat_entry,reprMon_val,repeated,Mon.entry,
    block_apply,ite_and]

omit [Module Bit V] in
theorem tensor_mem {P : Unitary V} (h : P ∈ Paulis V) :
    tensorI P ∈ Paulis (Bit × V) := by
  obtain ⟨a,⟨⟨v,hv⟩,s⟩,rfl⟩ := h
  rw [tensor_repr]
  refine ⟨repeated a,⟨⟨(0,v),fun x => ?_⟩,s.comp aff_id.snd⟩,rfl⟩
  cases x
  simp [repeated,block_apply,hv]

theorem factor_pauli {P : Unitary (Bit × V)} (h : P ∈ Paulis (Bit × V)) :
    ∃ (M : Unitary V) (b : Bit) (β : Bit → Phase), M ∈ Paulis V ∧ Aff β ∧
      P = tensorI M * flipU V b * charU V β := by
  obtain ⟨a,⟨⟨⟨b,v⟩,hv⟩,s⟩,rfl⟩ := h
  let m : Mon V := ⟨translate v,fun x => a.s (0,x)⟩
  let β := fun c => a.s (c,0) - a.s 0
  have t : Aff β := by
    intro w x y
    simp only [inc,β,sub_sub_sub_cancel_right]
    simpa [inc] using s (w,0) (x,0) (y,0)
  have w : m ∈ pauli V :=
    ⟨⟨v,fun _ => rfl⟩,s.comp ((aff_const 0).pair aff_id)⟩
  refine ⟨reprMon m,b,β,⟨m,w,rfl⟩,t,?_⟩
  rw [tensor_repr,flipU,charU,← map_mul,← map_mul]
  congr 1
  apply Mon.ext
  · ext ⟨c,x⟩ : 1
    simp [hv,repeated,m,block_apply,translate_apply]
  · funext ⟨c,x⟩
    have d := s.step (0,x) (c,0)
    simpa [repeated,m,translate_apply,β,inc] using d

end
end PauliPeriod
