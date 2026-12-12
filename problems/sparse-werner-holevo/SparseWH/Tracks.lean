import SparseWH.BowSeed

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Sparsity-preserving transport through the Route bijections in
    WernerHolevo.Spread, using the bowtie core in place of the clique. -/

variable {X J : Type} [Fintype X] [Fintype J]

structure Tracks (R : Route X) (P : Packet (Sites X)) : Prop where
  thin : Thin 3 P.chart
  center : ∀ a b, Bow.E a b → P.covers (R.core a) (R.core b)
  along : ∀ x y, R.edge x y → ∀ u v, P.covers (some (x,u)) (some (y,v))

def Prepared (R : Route X) :=
  Slim 3 (disjoint Bow.E (Ports.cyclic R.k)) ∧ Slim 3 (expand R.rest.link)

omit [Fintype X] in
theorem squares (f : J → Fin 4 → X) : Slim 3 (expand (Outside.squares f).link) := by
  apply ((Cycle.even (k := 4) (by decide : 4 ≤ 4) rfl).many J).along
    (Equiv.prodAssoc J (Fin 4) Bool)
  exact fun _ _ h => h

theorem tracks {R : Route X} (h : R.Full) (hr : Prepared R) :
    ∃ P, Tracks R P := by
  obtain ⟨P,k,hP⟩ := hr.1.join hr.2
  let f := Equiv.ofBijective R.vertex (R.bijective h)
  refine ⟨P.push f,k.push f,?_,?_⟩
  · intro a b hab
    exact (P.push_covers f (.inl (.inl a)) (.inl (.inl b))).mpr (hP _ _ hab)
  rintro x y (⟨i,j,hij,rfl,rfl⟩|⟨i,j,hij,rfl,rfl⟩) u v
  · exact (P.push_covers f (.inl (.inr (i,u))) (.inl (.inr (j,v)))).mpr (hP _ _ hij)
  exact (P.push_covers f (.inr (i,u)) (.inr (j,v))).mpr (hP _ _ hij)

namespace Tracks

variable {R : Route X} {P : Packet (Sites X)}

theorem both (h : Tracks R P) {x y} (hc : R.link x y) (u v) :
    P.covers (some (x,u)) (some (y,v)) := by
  rcases hc with h'|h'
  · exact h.along x y h' u v
  exact Packet.covers_symm (h.along y x h' v u)

theorem tip (h : Tracks R P) (b u) : P.covers none (some (R.hole b,u)) :=
  h.center none (some (b,u)) True.intro

theorem pair (h : Tracks R P) (b u v) :
    P.covers (some (R.hole b,u)) (some (R.hole b,v)) :=
  h.center (some (b,u)) (some (b,v)) rfl

end Tracks

open Rounds

theorem odd_ready {t : ℕ} (i : Z t) : Prepared (oddRow i) :=
  ⟨Bow.slim.join (Cycle.even (k := 4) (by decide : 4 ≤ 4) rfl),squares (oddRest i)⟩

theorem even_ready {t : ℕ} (i : Color t) : Prepared (rows (fun _ => none) i) := by
  cases i with
  | none =>
    have h : 4 ≤ Length t := by unfold Length; omega
    exact ⟨Bow.slim.join (Cycle.even (k := Length t) h (by unfold Length; omega)),
      Slim.empty (V := Empty × Bool) (fun _ _ => False)⟩
  | some i =>
    exact ⟨Bow.slim.join (Cycle.even (k := 6) (by decide : 4 ≤ 6) rfl),squares (four (i-half t))⟩

end SparseWH
