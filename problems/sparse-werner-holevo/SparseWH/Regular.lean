import SparseWH.Slots

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

open WernerHolevo.Matching

variable {m : ℕ} {J : Type} [Fintype J] (f : J ↪ Fin m × Bool)

def chosen : J ↪ Cell m where
  toFun j := ((f j).1,(f j).2,!(f j).2)
  inj' := by
    intro x y he
    exact f.injective (congrArg (fun u : Cell m => (u.1,u.2.1)) he)

def regular (i : Color m) (s t) (x : Site (Color m) J) :=
  wrap J i s t (Exchange.keep (chosen f) ((wrap J i s t).symm x))

theorem regular_inv (i s t) : Function.Involutive (regular f i s t) := by
  intro x
  rw [regular,regular,Equiv.symm_apply_apply,Exchange.keep_invol,Equiv.apply_symm_apply]

theorem regular_eq (i : Color m) (s t) (x : Site (Color m) J) :
    regular f i s t x=x ↔ group x=some i := by
  rw [regular,← Equiv.eq_symm_apply,Exchange.keep_fixed]
  constructor
  · rintro ⟨b,hb⟩
    rw [← (wrap J i s t).apply_symm_apply x,hb]
    rfl
  rintro h
  rcases x with ⟨j,b⟩|⟨j,z⟩
  · change some j=some i at h
    cases Option.some.inj h
    exact ⟨b,(wrap J i s t).symm_apply_eq.mpr rfl⟩
  simp [group] at h

theorem regular_retain (i s t k) (h : ¬∃ j, chosen f j=k) :
    regular f i s t (left i s k) = right i t k := by
  change regular f i s t (wrap J i s t (.inr (.inl (k,false)))) = _
  rw [regular,Equiv.symm_apply_apply,Exchange.keep,Sum.map_inr,Exchange.act,dif_neg h]
  rfl

theorem regular_first (i s t j) :
    regular f i s t (left i s (chosen f j)) = .inr (j,s ^^ t) := by
  change regular f i s t (wrap J i s t (.inr (.inl (chosen f j,false)))) = _
  rw [regular,Equiv.symm_apply_apply,Exchange.keep,Sum.map_inr,Exchange.sent]
  change Sum.inr (_,(_ ^^ _) ^^ false) = _
  simp

theorem regular_second (i s t j) :
    regular f i s t (right i t (chosen f j)) = .inr (j,!(s ^^ t)) := by
  change regular f i s t (wrap J i s t (.inr (.inl (chosen f j,true)))) = _
  rw [regular,Equiv.symm_apply_apply,Exchange.keep,Sum.map_inr,Exchange.sent]
  change Sum.inr (_,(_ ^^ _) ^^ true) = _
  simp

end Houses

end SparseWH
