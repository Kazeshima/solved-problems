import WernerHolevo.Shapes

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {t : ℕ}

def oddPath (i : Z t) := square (rowOdd i).a (rowOdd i).b
def oddRest (i : Z t) (j : Fin t) := square ((rowOdd i).first j) ((rowOdd i).second j)

def oddRow (i : Z t) : Route (Points (Z t)) where
  hole b := (i,b)
  k := 4
  hk := by decide
  path := oddPath i
  rest := Outside.squares (oddRest i)

theorem odd_full (i : Z t) : (oddRow i).Full where
  amount := by
    change 2 + 4 + Fintype.card (Fin t × Fin 4) = _
    simp [Points,cardZ]
    omega
  spreads := by
    rintro ⟨x,u⟩
    rcases (rowOdd i).hits x with h|h|h|⟨j,h|h⟩
    · exact Or.inl ⟨u,Prod.ext h.symm rfl⟩
    · subst x
      exact Or.inr (Or.inl (square_left _ _ u))
    · subst x
      exact Or.inr (Or.inl (square_right _ _ u))
    · subst x
      obtain ⟨k,hk⟩ := square_left ((rowOdd i).first j) ((rowOdd i).second j) u
      exact Or.inr (Or.inr ⟨(j,k),hk⟩)
    subst x
    obtain ⟨k,hk⟩ := square_right ((rowOdd i).first j) ((rowOdd i).second j) u
    exact Or.inr (Or.inr ⟨(j,k),hk⟩)

theorem odd_schedule (t : ℕ) : Schedule (oddRow (t := t)) where
  full := odd_full
  hole _ _ := rfl
  all := by
    rintro ⟨x,u⟩ ⟨y,v⟩ hxy
    let i := half t * (x+y)
    have h : x+y = (rowOdd i).center + (rowOdd i).center := (halved _).symm
    refine ⟨i,Or.inl ?_⟩
    rcases (rowOdd i).fibres h hxy with h|⟨j,h⟩
    · exact Or.inl (square_hits h u v)
    exact Or.inr (Outside.joins_square (f := oddRest i) (i := j) (square_hits h u v))

def oddCut (i : Z t) : Fin (oddRow i).k := (0 : Fin 4)

theorem odd_rainbow (t : ℕ) : Rainbow (oddRow (t := t)) oddCut := by
  rintro ⟨x,_|_⟩
  · refine ⟨x+1,Or.inl ?_⟩
    change (x+1-1,false) = (x,false)
    rw [add_sub_cancel_right]
  refine ⟨x-1,Or.inr ?_⟩
  change (x-1+1,true) = (x,true)
  rw [sub_add_cancel]

theorem odd_solutions (t : ℕ) :
    Optimal (Sites (Points (Z t))) ∧ Optimal (EndRound.V (Z t)) := by
  have h := odd_schedule t
  obtain ⟨_,h'⟩ := h.promote _ (odd_rainbow t)
  exact ⟨h.solve,h'.solve (by rw [cardZ]; omega)⟩

end Rounds

end WernerHolevo
