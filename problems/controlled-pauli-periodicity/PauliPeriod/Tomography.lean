import PauliPeriod.Centralizer
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Walsh orthogonality and completeness of the Pauli transfer matrix. -/

namespace PauliPeriod

noncomputable section

open Matrix

def signBit (x : Bit) := phase (twicePhase x)

theorem signBit_add (x y : Bit) : signBit (x+y) = signBit x * signBit y := by
  rw [signBit,twicePhase_add,phase_add]
  rfl

theorem signBit_zero : signBit 0 = 1 := phase_zero
theorem signBit_one : signBit 1 = -1 := Complex.I_sq

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] [DecidableEq V]

def dualize (V : Type) [AddCommGroup V] [Module Bit V] [Fintype V] :
    V ≃ₗ[Bit] (V →ₗ[Bit] Bit) := (Module.finBasis Bit V).toDualEquiv

theorem sign_sum (x : V) :
    (∑ u : V, signBit (dualize V u x)) =
      if x = 0 then (Fintype.card V : ℂ) else 0 := by
  split
  next h => simp [h,signBit_zero]
  next h =>
    obtain ⟨l,e⟩ := separation h
    obtain ⟨v,rfl⟩ := (dualize V).surjective l
    rw [map_zero] at e
    have d := (bit_cases (dualize V v x)).resolve_left e
    have w := Equiv.sum_comp (Equiv.addRight v) (fun u => signBit (dualize V u x))
    simp only [Equiv.coe_addRight, map_add, LinearMap.add_apply, signBit_add,
      d, signBit_one,mul_neg_one, Finset.sum_neg_distrib] at w
    have a := eq_neg_iff_add_eq_zero.mp w.symm
    rw [← two_mul] at a
    exact (mul_eq_zero.mp a).resolve_left two_ne_zero

theorem walsh {u : V → ℂ} (e : ∀ l : V →ₗ[Bit] Bit, ∑ i, u i * signBit (l i) = 0)
    (j : V) : u j = 0 := by
  have E : ∑ v : V, ∑ i : V, u i * signBit (dualize V v (i+j)) = 0 := by
    refine Finset.sum_eq_zero (fun v _ => ?_)
    simp only [map_add, signBit_add, ← mul_assoc, ← Finset.sum_mul, e, zero_mul]
  rw [Finset.sum_comm] at E
  have eq (i : V) : i+j = 0 ↔ i = j :=
    ⟨fun h => add_right_cancel (h.trans (twice j).symm),fun h => by rw [h,twice]⟩
  simp only [← Finset.mul_sum,sign_sum,eq,mul_ite,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at E
  exact (mul_eq_zero.mp E).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

theorem trace_detect {A : Matrix V V ℂ}
    (h : ∀ v l, (A*(axisU v l).val).trace = 0) : A = 0 := by
  have y (v : V) (l : V →ₗ[Bit] Bit) : ∑ i, A i (i+v) * signBit (l i) = 0 := by
    have t := h v l
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, axisU_entry, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, phase_add,
      ← mul_assoc, ← Finset.sum_mul] at t
    exact (mul_eq_zero.mp t).resolve_right (phase_ne _)
  ext i j : 1
  have e := walsh (u := fun x => A x (x+(j-i))) (y (j-i)) i
  rwa [add_sub_cancel] at e

abbrev Test (V : Type) := V × V × V × V

def probe (U : Unitary V) (i : Test V) : Unitary V :=
  U * axisU i.1 (dualize V i.2.1) * U⁻¹ * axisU i.2.2.1 (dualize V i.2.2.2)

def ptm (U : Unitary V) (i : Test V) := (probe U i).val.trace

theorem ptm_rigid {U W : Unitary V} (h : ptm U = ptm W) :
    Proportional U.val W.val := by
  apply proportional_from_conjugates (A' := U⁻¹.val) (B' := W⁻¹.val)
  · exact U.property.1
  · exact W.property.1
  intro v l
  obtain ⟨x,rfl⟩ := (dualize V).surjective l
  rw [← sub_eq_zero]
  apply trace_detect
  intro w t
  obtain ⟨y,rfl⟩ := (dualize V).surjective t
  rw [Matrix.sub_mul,Matrix.trace_sub, sub_eq_zero]
  exact congrFun h (v,x,w,y)

end
end PauliPeriod
