import PauliPeriod.Representation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Pauli squares and a convenient separating family of involutions. -/

namespace PauliPeriod

noncomputable section

open Matrix

def twicePhase (b : Bit) : Phase := if b = 0 then 0 else 2

theorem twicePhase_add (b c : Bit) : twicePhase (b+c) = twicePhase b + twicePhase c :=
  (show ∀ x y, twicePhase (x+y) = twicePhase x + twicePhase y by decide) b c

theorem twicePhase_inj : Function.Injective twicePhase :=
  fun x y => (show ∀ x y, twicePhase x = twicePhase y → x = y by decide) x y

theorem twicePhase_zero : twicePhase 0 = 0 := rfl

theorem twicePhase_twice (x : Bit) : twicePhase x + twicePhase x = 0 :=
  (twicePhase_add x x).symm.trans (by rw [cancel,twicePhase_zero])

theorem double_phase (x : Phase) : x+x+(x+x)=0 :=
  (show ∀ x : Phase, x+x+(x+x)=0 by decide) x

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem Aff.increment_twice {s : V → Phase} (h : Aff s) (v : V) :
    inc s v 0 + inc s v 0 = 0 := by
  have t := h.step v v
  rw [twice] at t
  have e := h.step 0 v
  rw [zero_add] at e
  rw [e,add_assoc] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem Aff.double_constant {s : V → Phase} (h : Aff s) (x : V) :
    s x + s x = s 0 + s 0 := by
  have e := h.step 0 x
  rw [zero_add] at e
  rw [e,add_add_add_comm,h.increment_twice,add_zero]

theorem Mon.pauli_square {a : Mon V} (h : a ∈ pauli V) :
    ∃ c : Phase, c+c = 0 ∧ a^2 = ⟨1,fun _ => c⟩ := by
  obtain ⟨⟨v,hv⟩,s⟩ := h
  refine ⟨a.s 0 + a.s 0 + inc a.s v 0,?_,?_⟩
  · rw [add_add_add_comm (a.s 0+a.s 0),double_phase,s.increment_twice,zero_add]
  · rw [sq]
    apply Mon.ext
    · ext x : 1
      rw [Mon.mul_p, Equiv.Perm.mul_apply, hv, hv, twice_right]
      rfl
    · funext x
      rw [Mon.mul_s, hv,s.step,add_right_comm,s.double_constant]

variable [Fintype V] [DecidableEq V]

theorem pauli_square {P : Unitary V} (h : P ∈ Paulis V) :
    ∃ c : ℂ, c^2 = 1 ∧ P.val^2 = c • 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨c,hc,e⟩ := Mon.pauli_square ha
  refine ⟨phase c, by rw [sq,← phase_add,hc,phase_zero],?_⟩
  rw [reprMon_val, sq, ← Mon.mul_mat, ← sq, e]
  ext i j : 1
  simp [Mon.entry, Matrix.one_apply]

def axis (v : V) (l : V →ₗ[Bit] Bit) : Mon V :=
  ⟨translate v,fun x => twicePhase (l x) + if l v = 0 then 0 else 1⟩

omit [Fintype V] [DecidableEq V] in
theorem axis_pauli (v : V) (l : V →ₗ[Bit] Bit) : axis v l ∈ pauli V := by
  refine ⟨⟨v,fun _ => rfl⟩,?_⟩
  exact (aff_additive (p := fun x => twicePhase (l x))
    (fun x y => by simp only [map_add,twicePhase_add])).add (aff_const _)

omit [Fintype V] [DecidableEq V] in
theorem axis_inv (v : V) (l : V →ₗ[Bit] Bit) : axis v l ^ 2 = 1 := by
  rw [sq]
  apply Mon.ext
  · ext x : 1
    exact twice_right x v
  · funext x
    simp only [Mon.mul_s,axis, translate_apply, map_add, twicePhase_add, Mon.one_s]
    generalize l x = a
    generalize l v = b
    exact (show ∀ a b : Bit,
      twicePhase a + twicePhase b + (if b = 0 then 0 else 1) +
        (twicePhase a + if b = 0 then 0 else 1) = 0 by decide) _ _

def axisU (v : V) (l : V →ₗ[Bit] Bit) := reprMon (axis v l)

theorem axisU_mem (v : V) (l : V →ₗ[Bit] Bit) : axisU v l ∈ Paulis V :=
  ⟨_,axis_pauli v l,rfl⟩

theorem axisU_inv (v : V) (l : V →ₗ[Bit] Bit) : axisU v l ^ 2 = 1 := by
  rw [axisU,← map_pow,axis_inv,map_one]

theorem axisU_entry (v : V) (l : V →ₗ[Bit] Bit) (i j : V) :
    (axisU v l).val i j =
      if i = j+v then phase (twicePhase (l j) + if l v = 0 then 0 else 1) else 0 := rfl

end
end PauliPeriod
