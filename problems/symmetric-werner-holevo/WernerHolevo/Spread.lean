import WernerHolevo.Routes

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

abbrev Sites (X : Type) := Option (X × Bool)

namespace Route

abbrev Core := Sites Bool
variable {X : Type} (R : Route X)

def core : Core → Sites X
  | none => none
  | some (i,b) => some (R.hole i,b)

abbrev Classes := (Core ⊕ Fin R.k × Bool) ⊕ R.rest.Y × Bool

def vertex : R.Classes → Sites X
  | .inl (.inl a) => R.core a
  | .inl (.inr (j,b)) => some (R.path j,b)
  | .inr (j,b) => some (R.rest.site j,b)

variable [Fintype X]

theorem bijective (h : R.Full) : Function.Bijective R.vertex := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro (_|⟨x,b⟩)
    · exact ⟨.inl (.inl none),rfl⟩
    rcases h.spreads x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨.inl (.inl (some (i,b))),rfl⟩
    · exact ⟨.inl (.inr (i,b)),rfl⟩
    exact ⟨.inr (i,b),rfl⟩
  have hc := h.amount
  simp [Classes,Core,Sites]
  omega

structure Tracks (P : Packet (Sites X)) : Prop where
  center : ∀ a b, a ≠ b → P.covers (R.core a) (R.core b)
  along : ∀ x y, R.edge x y → ∀ u v, P.covers (some (x,u)) (some (y,v))

theorem tracked (h : R.Full) : ∃ P, R.Tracks P := by
  let e : Core ≃ Five.X := Fintype.equivOfCardEq (by simp [Core,Sites,Five.X])
  have g : Feasible (disjoint (fun a b : Core => a ≠ b) (Ports.cyclic R.k)) := by
    apply (Ports.main_cycle R.hk).along (Equiv.sumCongr e (Equiv.refl _))
    rintro (a|a) (b|b) hab
    · exact fun he => (show a ≠ b from hab) (e.injective he)
    · exact False.elim hab
    · exact False.elim hab
    exact hab
  obtain ⟨P,hP⟩ := g.join R.rest.fill
  let f := Equiv.ofBijective R.vertex (R.bijective h)
  refine ⟨P.push f,?_,?_⟩
  · intro a b hab
    exact (P.push_covers f (.inl (.inl a)) (.inl (.inl b))).mpr (hP _ _ hab)
  rintro x y (⟨i,j,hij,rfl,rfl⟩|⟨i,j,hij,rfl,rfl⟩) u v
  · exact (P.push_covers f (.inl (.inr (i,u))) (.inl (.inr (j,v)))).mpr (hP _ _ hij)
  exact (P.push_covers f (.inr (i,u)) (.inr (j,v))).mpr (hP _ _ hij)

end Route

end WernerHolevo
