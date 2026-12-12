import SparseWH.Frame

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

/-- A union of even cycles splits into two matchings. -/
structure Pairing {Y : Type} (E : Y → Y → Prop) where
  mate : Bool → Y → Y
  inv : ∀ t, Function.Involutive (mate t)
  free : ∀ t x, mate t x ≠ x
  meets : ∀ a b, E a b → ∃ t, mate t a=b

namespace Pairing

variable {k : ℕ} {Y Z : Type}

def side (x : Fin k) := decide (x.val%2=1)

theorem alternate (he : k%2=0) (x : Fin k) : side (finRotate k x) ≠ side x := by
  simp [side,Ports.turn_val]
  split <;> omega

theorem alternate' (he : k%2=0) (x : Fin k) : side ((finRotate k).symm x) ≠ side x := by
  simpa using (alternate he ((finRotate k).symm x)).symm

def step (t : Bool) (x : Fin k) := if side x=t then finRotate k x else (finRotate k).symm x

def cycle (he : k%2=0) : Pairing (@Adjacent k) where
  mate := step
  inv := by
    intro t x
    by_cases h : side x=t
    · simp [step,← h,alternate he]
    have ht : side ((finRotate k).symm x)=t := by
      have hh := alternate' he x
      cases ha : side x <;> cases hb : side ((finRotate k).symm x) <;> cases t <;>
        simp_all
    simp [step,h,ht]
  free := by
    intro t x
    unfold step
    split
    · exact fun hz => alternate he x (congrArg side hz)
    exact fun hz => alternate' he x (congrArg side hz)
  meets := by
    rintro a b (rfl|rfl)
    · exact ⟨side a,if_pos rfl⟩
    exact ⟨side b,by simp [step,alternate he]⟩

def quad (J : Type) : Pairing (copies J (@Adjacent 4)) where
  mate t x := (x.1,(cycle (by decide : 4%2=0)).mate t x.2)
  inv := fun t x => Prod.ext rfl ((cycle (by decide : 4%2=0)).inv t _)
  free := fun t x h => (cycle (by decide : 4%2=0)).free t _ (congrArg Prod.snd h)
  meets := by
    intro a b h
    obtain ⟨t,ht⟩ := (cycle (by decide : 4%2=0)).meets a.2 b.2 h.2
    exact ⟨t,Prod.ext h.1 ht⟩

def empty (E : Empty → Empty → Prop) : Pairing E where
  mate _ := id
  inv _ x := isEmptyElim x
  free _ x := isEmptyElim x
  meets x := isEmptyElim x

def join {E : Y → Y → Prop} {F : Z → Z → Prop} (P : Pairing E) (Q : Pairing F) :
    Pairing (disjoint E F) where
  mate t := Sum.map (P.mate t) (Q.mate t)
  inv := by
    rintro t (a|a)
    · exact congrArg Sum.inl (P.inv t a)
    exact congrArg Sum.inr (Q.inv t a)
  free := by
    rintro t (a|a)
    · exact fun h => P.free t a (Sum.inl.inj h)
    exact fun h => Q.free t a (Sum.inr.inj h)
  meets := by
    rintro (a|a) (b|b) h
    · obtain ⟨t,ht⟩ := P.meets _ _ h
      exact ⟨t,congrArg Sum.inl ht⟩
    · exact False.elim h
    · exact False.elim h
    obtain ⟨t,ht⟩ := Q.meets _ _ h
    exact ⟨t,congrArg Sum.inr ht⟩

end Pairing

end Triad

end SparseWH
