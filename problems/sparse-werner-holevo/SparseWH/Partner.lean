import SparseWH.Square

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Partner

variable {X : Type} [Fintype X]

def first (p : X → X) (x : X) := (Fintype.equivFin X x) < (Fintype.equivFin X (p x))

variable {p : X → X} (hp : Function.Involutive p) (h : ∀ x, p x ≠ x)
include hp h

theorem flip (x) : first p (p x) ↔ ¬ first p x := by
  have hn := (Fintype.equivFin X).injective.ne (h x)
  rw [first,hp,first,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left hn)

def lower (p : X → X) (x : X) := if first p x then x else p x

theorem lower_first (x) : first p (lower p x) := by
  rw [lower]
  split
  · assumption
  exact (flip hp h x).mpr ‹_›

theorem same_lower (x) : lower p (p x) = lower p x := by
  simp only [lower,flip hp h,hp x]
  split_ifs <;> rfl

abbrev Source (p : X → X) := {x : X // first p x}

def label (x : X) :
    Source p × Bool := (⟨lower p x, lower_first hp h x⟩, decide (¬first p x))

def order : X ≃ Source p × Bool where
  toFun := label hp h
  invFun x := if x.2 then p x.1.val else x.1.val
  left_inv x := by
    by_cases hs : first p x <;> simp [label,lower,hs,hp x]
  right_inv := by
    rintro ⟨⟨x,hx⟩,b⟩
    cases b <;> simp [label,lower,hx,flip hp h,hp x]

theorem match_single :
    Single (fun a b : X × Bool => p a.1=b.1) := by
  let e := ((order hp h).prodCongr (Equiv.refl Bool)).trans
    (Equiv.prodAssoc (Source p) Bool Bool)
  apply (Blocks.single.many (Source p)).along e
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  change p x = y at he
  subst y
  change (label hp h x).1 = (label hp h (p x)).1 ∧
    (label hp h x).2 ≠ (label hp h (p x)).2
  simp [label,same_lower hp h,flip hp h]

end Partner

end SparseWH
