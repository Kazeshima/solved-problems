import SparseWH.Links
import SparseWH.Triangle

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Zig

abbrev V (r : ℕ) := Sites (Option (Z r))

def poleSite {r : ℕ} : Option Bool → V r
  | none => none
  | some b => some (none,b)

variable {r : ℕ} [NeZero (2*r)]

def split (r : ℕ) [NeZero (2*r)] : V r ≃ Option Bool ⊕ Fin (2*r) × Bool where
  toFun
    | none => .inl none
    | some (none,b) => .inl (some b)
    | some (some x,b) => .inr (clock r x,b)
  invFun
    | .inl a => poleSite a
    | .inr (i,b) => some (some ((clock r).symm i),b)
  left_inv := by
    rintro (_|⟨(_|x),b⟩) <;> simp [poleSite]
  right_inv := by
    rintro ((_|b)|⟨i,b⟩) <;> simp [poleSite]

structure Last (P : Packet (V r)) : Prop where
  thin : Thin 3 P.chart
  pole : ∀ a b, P.covers (poleSite a) (poleSite b)
  along : ∀ x u v, P.covers (some (some x,u)) (some (some (x+1),v))

theorem final_round (hr : 5 ≤ r) : ∃ P : Packet (V r), Last P := by
  let e : Option Bool ≃ Loops.Triangle.X :=
    Fintype.equivOfCardEq (by simp [Loops.Triangle.X])
  have g : Slim 3 (disjoint (fun _ _ : Option Bool => True) (Ports.cyclic (2*r))) := by
    apply (Tri.packed (k := 2*r) (by omega) (by omega)).along
      (Equiv.sumCongr e (Equiv.refl _))
    rintro (a|a) (b|b) h
    · exact True.intro
    · exact False.elim h
    · exact False.elim h
    exact h
  obtain ⟨P,ht,hP⟩ := g
  refine ⟨P.pull (split r),ht.pull _,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> apply hP <;> exact True.intro
  intro x u v
  apply hP
  exact Or.inl (clock_next x)

end Zig

end SparseWH
