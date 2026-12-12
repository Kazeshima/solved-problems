import PauliPeriod.Affine
import PauliPeriod.Monomial
import PauliPeriod.Selector

/-! Discrete Paulis and the Clifford test for monomial gates. -/

namespace PauliPeriod

variable {V : Type} [AddCommGroup V] {p : Equiv.Perm V}

def Translation (p : Equiv.Perm V) := ∃ v, ∀ x, p x = x+v

theorem Translation.aff (h : Translation p) : Aff (fun x => p x) := by
  obtain ⟨v,hv⟩ := h
  simp only [hv]
  exact aff_id.add (aff_const v)

theorem Translation.inv (h : Translation p) : Translation p⁻¹ := by
  obtain ⟨v,hv⟩ := h
  refine ⟨-v, fun x => ?_⟩
  apply p.injective
  rw [Equiv.Perm.apply_inv_self, hv, neg_add_cancel_right]

theorem Aff.inverse (h : Aff (fun x => p x)) : Aff (fun x => p⁻¹ x) := by
  intro v x y
  have hx := h.step (p⁻¹ x) (p⁻¹ (x+v) - p⁻¹ x)
  have hy := h.step (p⁻¹ y) (p⁻¹ (x+v) - p⁻¹ x)
  simp only [add_sub_cancel,Equiv.Perm.apply_inv_self,inc,zero_add] at hx hy
  have e := add_left_cancel hx
  rw [← e] at hy
  change p⁻¹ (x+v) - p⁻¹ x = p⁻¹ (y+v) - p⁻¹ y
  rw [← hy, Equiv.Perm.inv_apply_self, add_sub_cancel_left]

def pauli (V : Type) [AddCommGroup V] : Subgroup (Mon V) where
  carrier := {a | Translation a.p ∧ Aff a.s}
  one_mem' := ⟨⟨0,fun _ => (add_zero _).symm⟩,aff_const 0⟩
  mul_mem' := by
    rintro a b ⟨⟨v,hv⟩,s⟩ ⟨⟨w,hw⟩,t⟩
    refine ⟨⟨w+v,fun x => ?_⟩,(s.comp (Translation.aff ⟨w,hw⟩)).add t⟩
    rw [Mon.mul_p, Equiv.Perm.mul_apply, hv, hw, add_assoc]
  inv_mem' := by
    rintro a ⟨e,s⟩
    exact ⟨e.inv,(aff_additive (p := fun c : Phase => -c)
      (fun x y => neg_add x y)).comp (s.comp e.inv.aff)⟩

@[simp] theorem pauli_iff (a : Mon V) :
    a ∈ pauli V ↔ Translation a.p ∧ Aff a.s := Iff.rfl

@[simp] theorem pure_pauli (p : Equiv.Perm V) :
    Mon.pure p ∈ pauli V ↔ Translation p :=
  ⟨fun h => h.1,fun h => ⟨h,aff_const _⟩⟩

theorem mon_clifford {a : Mon V} (h : Aff (fun x => a.p x)) (e : Quad a.s) :
    Stage (pauli V) 1 a := by
  rw [stage_succ]
  rintro b ⟨⟨v,hv⟩,s⟩
  constructor
  · refine ⟨inc (fun x => a.p x) v 0, fun x => ?_⟩
    simp only [Mon.mul_p, Mon.inv_p, Equiv.Perm.mul_apply, hv]
    rw [h.step, Equiv.Perm.apply_inv_self]
  · have u : (a*b*a⁻¹).s = fun x => inc a.s v (a.p⁻¹ x) + b.s (a.p⁻¹ x) := by
      funext x
      simp only [Mon.mul_s, Mon.inv_p, Mon.inv_s, hv, inc]
      abel
    rw [u]
    exact ((e v).add s).comp h.inverse

theorem aff_of_clifford [Module Bit V] {a : Mon V} (h : Stage (pauli V) 1 a) :
    Aff (fun x => a.p x) := by
  intro v x y
  obtain ⟨b,hb⟩ := (pauli_iff _ |>.mp
    (stage_succ.mp h (Mon.pure (translate v)) (pure_pauli _ |>.mpr ⟨v,fun _ => rfl⟩))).1
  have u (z : V) := hb (a.p z)
  simp only [Mon.mul_p, Mon.inv_p, Equiv.Perm.mul_apply, Mon.pure_p, translate_apply,
    Equiv.Perm.inv_apply_self] at u
  simp only [inc,u, add_sub_cancel_left]

theorem three {p : Equiv.Perm V} (h : Quad (fun x => p⁻¹ x))
    (e : ∀ v, Aff (fun x => p (p⁻¹ x + v))) : Stage (pauli V) 2 (Mon.pure p) := by
  rw [stage_succ]
  rintro b ⟨⟨v,hv⟩,s⟩
  apply mon_clifford
  · simp only [Mon.mul_p, Mon.inv_p, Equiv.Perm.mul_apply, Mon.pure_p, hv]
    exact e v
  · change Quad (fun x => (Mon.pure p * b * (Mon.pure p)⁻¹).s x)
    simp only [Mon.mul_s, Mon.inv_s, Mon.inv_p, Mon.pure_p, Mon.pure_s,
      zero_add, neg_zero, add_zero]
    exact h.post s

end PauliPeriod
