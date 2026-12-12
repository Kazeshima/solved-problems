import PauliPeriod.Maximum
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Transport under changes of binary coordinates. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V W : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
  [Fintype W] [DecidableEq W] [AddCommGroup W] [Module Bit W]
  {k m j : ℕ} {U : Unitary V}

def relabel (e : V ≃ₗ[Bit] W) : Unitary V →* Unitary W where
  toFun g := ⟨reindexAlgEquiv ℂ ℂ e.toEquiv g.val, by
    let r := reindexAlgEquiv ℂ ℂ e.toEquiv
    have s : star (r g.val) = r (star g.val) := rfl
    rw [Matrix.mem_unitaryGroup_iff]
    change r _ * star (r _) = _
    rw [s,← map_mul,Matrix.mem_unitaryGroup_iff.mp g.property,map_one]⟩
  map_mul' a b := Subtype.ext (map_mul (reindexAlgEquiv ℂ ℂ e.toEquiv) a.val b.val)
  map_one' := Subtype.ext (map_one (reindexAlgEquiv ℂ ℂ e.toEquiv))

theorem relabel_entry (e : V ≃ₗ[Bit] W) (U : Unitary V) (x y : W) :
    (relabel e U).val x y = U.val (e.symm x) (e.symm y) := rfl

theorem relabel_symm (e : V ≃ₗ[Bit] W) (U : Unitary V) :
    relabel e.symm (relabel e U) = U := by
  apply Subtype.ext
  ext i j : 1
  simp [relabel_entry]

theorem relabel_mem (e : V ≃ₗ[Bit] W) (h : U ∈ Paulis V) :
    relabel e U ∈ Paulis W := by
  obtain ⟨a,⟨⟨v,d⟩,s⟩,rfl⟩ := h
  have t : Aff (fun x => a.s (e.symm x)) := s.comp (aff_additive (map_add e.symm))
  refine ⟨⟨translate (e v),fun x => a.s (e.symm x)⟩,⟨⟨e v,fun _ => rfl⟩,t⟩,?_⟩
  apply Subtype.ext
  ext i j : 1
  have g : e.symm i = e.symm j + v ↔ i = j + e v := by
    rw [← e.injective.eq_iff,e.apply_symm_apply,map_add,e.apply_symm_apply]
  simp [relabel_entry,reprMon_val,Mon.entry,translate_apply,d,g]

theorem stage_relabel (e : V ≃ₗ[Bit] W) :
    Stage (Paulis _) k (relabel e U) ↔ Stage (Paulis _) k U := by
  refine stage_map _ (Function.LeftInverse.injective (g := relabel e.symm)
    (relabel_symm e)) ?_
  ext g
  exact ⟨fun ⟨x,h,d⟩ => d ▸ relabel_mem e h,
    fun h => ⟨_,relabel_mem e.symm h,relabel_symm e.symm g⟩⟩

theorem level_relabel (e : V ≃ₗ[Bit] W) :
    Level (Paulis _) k (relabel e U) ↔ Level (Paulis _) k U :=
  and_congr_right (fun _ => stage_relabel e)

theorem period_relabel (e : V ≃ₗ[Bit] W) :
    Period (Paulis _) m (relabel e U) ↔ Period (Paulis _) m U := by
  have d (r : ℕ) : (relabel e U)^r ∈ Paulis W ↔ U^r ∈ Paulis V := by
    rw [← map_pow]
    exact stage_relabel (k := 0) e
  simp only [Period,d]

def withControl (e : V ≃ₗ[Bit] W) : (Bit × V) ≃ₗ[Bit] (Bit × W) :=
  (LinearEquiv.refl Bit Bit).prodCongr e

theorem ctrl_relabel (e : V ≃ₗ[Bit] W) (U : Unitary V) :
    ctrl (relabel e U) = relabel (withControl e) (ctrl U) := by
  apply Subtype.ext
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  have u (i : Bit) (z : W) : (withControl e).symm (i,z) = (i,e.symm z) := rfl
  rcases bit_cases a with rfl|rfl <;>
    simp [relabel_entry,u,ctrl_def,blockU_val,blockMat_entry, Matrix.one_apply]

theorem hit_relabel (e : V ≃ₗ[Bit] W) :
    Hit k m j (relabel e U) ↔ Hit k m j U := by
  simp only [Hit,ExactLevel,ctrl_relabel,level_relabel,period_relabel]

omit [DecidableEq V] [DecidableEq W] in
theorem coords (d : Fintype.card V = Fintype.card W) : Nonempty (V ≃ₗ[Bit] W) := by
  rw [Module.card_eq_pow_finrank (K := Bit) (V := V),
    Module.card_eq_pow_finrank (K := Bit) (V := W),show Fintype.card Bit = 2 from ZMod.card _] at d
  exact ⟨LinearEquiv.ofFinrankEq V W (Nat.pow_right_injective (by decide : 2 ≤ 2) d)⟩

end
end PauliPeriod
