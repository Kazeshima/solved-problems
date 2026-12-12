import WernerHolevo.LastPack
import WernerHolevo.Spread

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-- The two points assigned to each color. -/
abbrev Points (I : Type) := I × Bool

namespace EndRound

variable {I : Type}

abbrev V (I : Type) := Sites (Option (Points I))
abbrev Pole := Option Bool

def pole : Pole → V I
  | none => none
  | some b => some (none,b)

def zip (e : Points I ≃ Points I) : Pole ⊕ I × Loops.Square.X ≃ V I where
  toFun
    | .inl a => pole a
    | .inr (i,x,y) => some (some (e (i,x)),y)
  invFun
    | none => .inl none
    | some (none,y) => .inl (some y)
    | some (some a,y) => .inr ((e.symm a).1,(e.symm a).2,y)
  left_inv := by
    rintro ((_|b)|⟨i,x,y⟩) <;> simp [pole]
  right_inv := by
    rintro (_|⟨(_|a),b⟩) <;> simp [pole]

variable [Fintype I]

structure Accepts (e : Points I ≃ Points I) (P : Packet (V I)) : Prop where
  loop : ∀ a, P.covers a a
  pole : ∀ x y, P.covers (EndRound.pole x) (EndRound.pole y)
  pair : ∀ i x y, x ≠ y → ∀ u v, P.covers (some (some (e (i,x)),u)) (some (some (e (i,y)),v))

theorem exists_last (e : Points I ≃ Points I) (hn : 3 ≤ Fintype.card I) :
    ∃ P, Accepts e P := by
  let f : Pole ≃ Loops.Triangle.X :=
    Fintype.equivOfCardEq (by simp [Pole,Loops.Triangle.X])
  have g : Feasible (disjoint (fun _ _ : Pole => True) (copies I Loops.Square.Adj)) := by
    apply (Loops.last_pack I hn).along (Equiv.sumCongr f (Equiv.refl _))
    rintro (a|a) (b|b) h
    · exact True.intro
    · exact False.elim h
    · exact False.elim h
    exact h
  obtain ⟨P,hP⟩ := g
  refine ⟨P.push (zip e),?_,?_,?_⟩
  · intro a
    obtain ⟨(b|⟨i,x,y⟩),rfl⟩ := (zip e).surjective a
    · exact (P.push_covers _ _ _).mpr (hP _ _ True.intro)
    exact (P.push_covers _ _ _).mpr (hP _ _ ⟨rfl,Or.inl rfl⟩)
  · intro x y
    exact (P.push_covers (zip e) (.inl x) (.inl y)).mpr (hP _ _ True.intro)
  intro i x y h u v
  exact (P.push_covers (zip e) (.inr (i,x,u)) (.inr (i,y,v))).mpr
    (hP _ _ ⟨rfl,Or.inr h⟩)

end EndRound

end WernerHolevo
