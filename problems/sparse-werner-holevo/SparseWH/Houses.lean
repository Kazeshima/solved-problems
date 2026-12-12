import SparseWH.Exchange

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

abbrev Pair := Bool × Bool
abbrev Site (I J : Type) := (I × Pair) ⊕ J × Bool

variable {I J : Type}

def group : Site I J → Option I
  | .inl p => some p.1
  | .inr _ => none

def ordinary (J : Type) (i : I) :
    Pair ≃ Frame.Group (group (J := J)) (some i) where
  toFun p := ⟨.inl (i,p),rfl⟩
  invFun x := match x.1 with
    | .inl p => p.2
    | .inr _ => (false,false)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(⟨j,p⟩|⟨j,b⟩),h⟩
    · change some j=some i at h
      cases Option.some.inj h
      rfl
    simp [group] at h

def extra (I J : Type) :
    J × Bool ≃ Frame.Group (group (I := I) (J := J)) none where
  toFun p := ⟨.inr p,rfl⟩
  invFun x := by
    rcases x with ⟨(p|p),h⟩
    · simp [group] at h
    exact p
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(p|p),h⟩
    · simp [group] at h
    rfl

variable [Fintype I] [Fintype J]

theorem assemble (D : Frame (group (I := I) (J := J)))
    (hs : Kit 4) (he : Kit (2*Fintype.card J)) :
    Kit (4*Fintype.card I + 2*Fintype.card J) := by
  rw [show 4*Fintype.card I + 2*Fintype.card J = Fintype.card (Site I J) by
    simp [Site,Pair]; ring]
  apply D.assemble
  rintro (_|i)
  · letI : DecidablePred (fun x : Site I J => group x = none) := fun _ => Classical.propDecidable _
    convert he using 1
    refine (Fintype.card_congr (extra I J).symm).trans ?_
    simp [Nat.mul_comm]
  letI : DecidablePred (fun x : Site I J => group x = some i) := fun _ => Classical.propDecidable _
  convert hs using 1
  refine (Fintype.card_congr (ordinary J i).symm).trans ?_
  simp [Pair]

end Houses

end SparseWH
