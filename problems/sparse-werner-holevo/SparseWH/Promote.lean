import SparseWH.Patch

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

abbrev Full (I : Type) := Frame (Prod.fst : Rooms I → I)

variable {I : Type} (P : Full I) (i : I) (r : Slot)

def partner (x : Outside i) : Outside i :=
  ⟨P.mate (i,slot r) x.val,P.moves (i,slot r) _ x.property⟩

theorem partner_inv : Function.Involutive (partner P i r) :=
  fun x => Subtype.ext (P.inv (i,slot r) x.val)

theorem partner_free (x : Outside i) : partner P i r x ≠ x :=
  fun e => x.property ((P.fixed (i,slot r) x.val).mp (congrArg Subtype.val e))

variable [Fintype I]

def extra : Strip (Outside i × Bool) :=
  Strip.matching (partner_inv P i r) (partner_free P i r)

def promote (G : Grid (X ⊕ Patch)) : Grid (X ⊕ Here I) :=
  (G.add (extra P i r)).pull (split i)

theorem promote_twins {G : Bool → Grid (X ⊕ Patch)} (he : twins G)
    (a : Fin 2) : twins (fun t => promote P i (.inl (a,t)) (G t)) := by
  intro x
  change ((G true).add _).hole (split i x) = ((G false).add _).hole (split i x)
  cases split i x with
  | inl v => rw [Grid.hole_left,Grid.hole_left,he v]
  | inr v => rw [Grid.hole_right,Grid.hole_right]

variable (G : Grid (X ⊕ Patch)) (t : Bool)

theorem promote_inside (x y) (h : G.see t x y) :
    (promote P i r G).see t (embed i x) (embed i y) := by
  change (G.add _).see t (split i (embed i x)) (split i (embed i y))
  rw [inside,inside]
  exact G.see_left _ _ _ _ h

theorem promote_outside (j k : I) (x y : Six) (u v : Bool) (hj : j≠i) (hk : k≠i)
    (he : P.mate (i,slot r) (j,x) = (k,y)) :
    (promote P i r G).see t (.inr (j,x,u)) (.inr (k,y,v)) := by
  change (G.add _).see t (split i _) (split i _)
  rw [external i x u hj,external i y v hk]
  apply G.see_right
  exact Strip.matching_see _ _ _ _ u v (Subtype.ext he)

end Triad

end SparseWH
