import SparseWH.Field
import SparseWH.Assign
import WernerHolevo.Grow

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Insert a coordinate site and a Hadamard site just before 0.
    Uses the indexing and boundary argument of WernerHolevo.Grow. -/

namespace Insert

open Ports

def plain : Mark := ⟨0,0⟩
def unit : Mark := ⟨1,0⟩

variable {k : ℕ}

theorem extend_next (f : Fin k → Mark) (h : ∀ i : Fin k, i.val = 0 → f i = plain)
    (i : Fin k) :
    extend f plain unit (finRotate (k+2) (Fin.castAdd 2 i)) = f (finRotate k i) := by
  unfold extend
  split
  · congr 1
    apply Fin.ext
    change (finRotate (k+2) (Fin.castAdd 2 i)).val = _
    simp only [turn_val,Fin.coe_castAdd] at *
    split_ifs at * <;> omega
  split
  · symm
    apply h
    simp only [turn_val,Fin.coe_castAdd] at *
    split_ifs at * <;> omega
  simp only [turn_val,Fin.coe_castAdd] at *
  split_ifs at * <;> omega

theorem extend_after (f : Fin k → Mark) (hk : 3 ≤ k)
    (h : ∀ i : Fin k, i.val = 0 → f i = plain)
    (b : Bool) :
    extend f plain unit (finRotate (k+2) (atEnd k b)) = if b then plain else unit := by
  unfold extend
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
  · rename_i he
    simp only [turn_val,atEnd,Bool.false_eq_true,↓reduceIte] at he
    split_ifs at he <;> omega
  · split
    · exfalso
      simp only [turn_val,atEnd,Bool.false_eq_true,↓reduceIte] at *
      split_ifs at * <;> omega
    rfl
  · apply h
    change (finRotate (k+2) (atEnd k true)).val = _
    simp only [turn_val, atEnd,↓reduceIte]
    split <;> omega
  · exfalso
    rename_i he
    simp only [turn_val,atEnd,↓reduceIte] at he
    split_ifs at he <;> omega

def grow (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ) :=
  net (k := k+2) (by omega) (extend p ⟨d,0⟩ ⟨d+2,0⟩) (extend q plain unit)


theorem alternatives (j : Fin (k+2)) :
    (∃ i : Fin k, j = Fin.castAdd 2 i) ∨ ∃ b, j = atEnd k b := by
  by_cases h : j.val < k
  · exact Or.inl ⟨⟨j.val,h⟩,rfl⟩
  by_cases h' : j.val=k
  · exact Or.inr ⟨false,Fin.ext h'⟩
  exact Or.inr ⟨true,Fin.ext (show j.val=k+1 by omega)⟩

def small (e : Bool × Bool × Bool) : Tag :=
  if e.1 then ⟨if e.2.1 then 3 else 2,.solo (!e.2.2)⟩
  else ⟨if e.2.2 then 1 else 0,.solo e.2.1⟩

theorem small_assigned : Assigned small 4 := by
  apply Assigned.of_check
  unfold Assigned.check
  decide +kernel

theorem grow_old (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = plain)
    (i : Fin k) (x y : Bool) :
    Field.tag (grow hk p q d) (Fin.castAdd 2 i,x,y) =
      Field.tag (net hk p q) (i,x,y) := by
  simp only [Field.tag,Field.dense,Network.label,Network.edge,Network.paint,
    Network.node,grow,net,extend_old,extend_next q h]

theorem grow_new (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = plain)
    (b x y : Bool) :
    Field.tag (grow hk p q d) (atEnd k b,x,y) = (small (b,x,y)).plus d := by
  simp only [Field.tag,Field.dense,Network.label,Network.edge,Network.paint,
    Network.node,grow,net,extend_end,extend_after q hk h, small, Tag.plus, addMark]
  cases b <;> cases x <;> cases y <;> simp [Axis.label,Nat.add_assoc,plain,unit]

end Insert

end SparseWH
