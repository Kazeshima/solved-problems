import PauliPeriod.Representation
import PauliPeriod.Control

/-! Block diagonal gates and a positive binary control, in the full unitary group. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

def blockMat (A : Bit → Unitary V) : Matrix (Bit × V) (Bit × V) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then (A i.1).val i.2 j.2 else 0

theorem blockMat_entry (A : Bit → Unitary V) (i j : Bit × V) :
    blockMat A i j = if i.1 = j.1 then (A i.1).val i.2 j.2 else 0 := rfl

theorem blockMat_one : blockMat (1 : Bit → Unitary V) = 1 := by
  ext ⟨c,x⟩ ⟨d,y⟩ : 1
  by_cases e : c = d <;> simp [blockMat,Matrix.one_apply,e]

theorem blockMat_mul (A B : Bit → Unitary V) : blockMat (A*B) = blockMat A * blockMat B := by
  ext ⟨c,x⟩ ⟨d,y⟩ : 1
  simp only [Matrix.mul_apply, blockMat_entry, Pi.mul_apply, Fintype.sum_prod_type,
    Matrix.UnitaryGroup.mul_val, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split <;> simp [*]

theorem blockMat_inv (A : Bit → Unitary V) : blockMat A⁻¹ = star (blockMat A) := by
  ext ⟨c,x⟩ ⟨d,y⟩ : 1
  by_cases e : c = d
  · subst d
    simp [blockMat_entry,Matrix.star_apply]
  · simp [blockMat_entry,Matrix.star_apply,e,Ne.symm e]

def blockU : (Bit → Unitary V) →* Unitary (Bit × V) where
  toFun A := ⟨blockMat A, by
    rw [Matrix.mem_unitaryGroup_iff, ← blockMat_inv, ← blockMat_mul,
      mul_inv_cancel,blockMat_one]⟩
  map_one' := Subtype.ext blockMat_one
  map_mul' A B := Subtype.ext (blockMat_mul A B)

theorem blockU_val (A : Bit → Unitary V) : (blockU A).val = blockMat A := rfl

def ctrl : Unitary V →* Unitary (Bit × V) where
  toFun A := blockU (fun c => if c = 0 then 1 else A)
  map_one' := by
    change blockU _ = 1
    simp
    exact map_one blockU
  map_mul' A B := by
    rw [← map_mul]
    congr 1
    funext c
    split <;> simp [*]

theorem ctrl_def (A : Unitary V) :
    ctrl A = blockU (fun c => if c = 0 then 1 else A) := rfl

theorem ctrl_pure (p : Equiv.Perm V) :
    ctrl (reprMon (Mon.pure p)) = reprMon (Mon.pure (control p)) := by
  apply Subtype.ext
  ext ⟨c,x⟩ ⟨d,y⟩ : 1
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases d with rfl | rfl <;>
    simp [ctrl_def,blockU_val,blockMat_entry,reprMon_val,Mon.entry,control,
      block_apply,Matrix.one_apply]

def tensorI (A : Unitary V) := blockU (fun _ => A)

theorem blockU_injective : Function.Injective (blockU (V := V)) := by
  intro A B e
  funext c
  apply Subtype.ext
  ext i j : 1
  have t := congrArg (fun u : Unitary (Bit × V) => u.val (c,i) (c,j)) e
  simpa only [blockU_val, blockMat_entry, ↓reduceIte] using t

end
end PauliPeriod
