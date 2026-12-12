import WernerHolevo.Shapes

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

abbrev Color (t : ℕ) := Option (Z t)
abbrev Spot (t : ℕ) := Points (Color t)

variable {t : ℕ}

def six (i : Z t) := hex (some i) (some (i+1)) none
def four (i : Z t) (j : Fin t) :=
  square (some ((rowEven i).first j)) (some ((rowEven i).second j))

def plain (i : Z t) : Route (Spot t) where
  hole b := (some (i+half t),b)
  k := 6
  hk := by decide
  path := six i
  rest := Outside.squares (four i)

def switch (i : Z t) (d : Fin t) : Route (Spot t) where
  hole b := (some (i+half t),b)
  k := 4
  hk := by decide
  path := four i d
  rest := (Outside.ring (six i) (by decide) rfl).merge
    (Outside.squares (fun j : {j // j ≠ d} => four i j.val))

structure Fits (i : Z t) (P : Route (Spot t)) : Prop where
  full : P.Full
  hole : ∀ b, P.hole b = (some (i+half t),b)
  main : ∀ x y, Near (six i) x y → P.edge x y
  other : ∀ j x y, Near (four i j) x y → P.edge x y

theorem finite_spread (i : Z t) (p : Spot t) :
    (∃ b, (some (i+half t),b) = p) ∨ (∃ a, six i a = p) ∨ ∃ j b, four i j b = p := by
  rcases p with ⟨(_|x),u⟩
  · exact Or.inr (Or.inl (hex_sites _ _ _ _ u (Or.inr (Or.inr rfl))))
  rcases (rowEven i).hits x with h|h|h|⟨j,h|h⟩
  · exact Or.inl ⟨u,Prod.ext (congrArg some h.symm) rfl⟩
  · subst x
    exact Or.inr (Or.inl (hex_sites _ _ _ _ u (Or.inl rfl)))
  · subst x
    exact Or.inr (Or.inl (hex_sites _ _ _ _ u (Or.inr (Or.inl rfl))))
  · subst x
    exact Or.inr (Or.inr ⟨j,square_left _ _ u⟩)
  subst x
  exact Or.inr (Or.inr ⟨j,square_right _ _ u⟩)

theorem plain_fits (i : Z t) : Fits i (plain i) where
  full := {
    amount := by
      change 2 + 6 + Fintype.card (Fin t × Fin 4) = _
      simp [Spot,Points,Color,cardZ]
      omega
    spreads := by
      intro p
      rcases finite_spread i p with h|h|⟨j,b,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr ⟨(j,b),h⟩)
  }
  hole _ := rfl
  main _ _ h := Or.inl h
  other _ _ _ h := Or.inr (Outside.joins_square h)

theorem switch_fits (i : Z t) (d : Fin t) : Fits i (switch i d) where
  full := {
    amount := by
      change 2 + 4 + Fintype.card (Fin 6 ⊕ ({j // j ≠ d} × Fin 4)) = _
      have ht := d.isLt
      simp [Spot,Points,Color,cardZ,Fintype.card_subtype_compl]
      omega
    spreads := by
      intro p
      rcases finite_spread i p with h|⟨j,h⟩|⟨j,b,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨.inl j,h⟩)
      by_cases hj : j=d
      · subst j
        exact Or.inr (Or.inl ⟨b,h⟩)
      exact Or.inr (Or.inr ⟨.inr (⟨j,hj⟩,b),h⟩)
  }
  hole _ := rfl
  main _ _ h := Or.inr (Outside.mergeL (P := Outside.ring (six i) (by decide) rfl) h)
  other j _ _ h := by
    by_cases hj : j=d
    · subst j
      exact Or.inl h
    exact Or.inr (Outside.mergeR (Outside.joins_square
      (f := fun z : {z // z ≠ d} => four i z.val) (i := ⟨j,hj⟩) h))

def useRow (i : Z t) : Option (Fin t) → Route (Spot t)
  | none => plain i
  | some d => switch i d

theorem useRow_fits (i : Z t) (d) : Fits i (useRow i d) := by
  cases d
  · exact plain_fits _
  exact switch_fits _ _

end Rounds

end WernerHolevo
