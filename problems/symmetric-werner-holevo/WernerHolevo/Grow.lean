import WernerHolevo.Allocate

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Ports

variable {k : ℕ}

def extend (f : Fin k → Mark) (u v : Mark) (j : Fin (k+2)) :=
  if h : j.val < k then f ⟨j.val,h⟩ else if j.val = k then u else v

def atEnd (k : ℕ) (b : Bool) : Fin (k+2) :=
  if b then ⟨k+1,by omega⟩ else ⟨k,by omega⟩

@[simp] theorem extend_old (f : Fin k → Mark) (u v i) :
    extend f u v (Fin.castAdd 2 i) = f i := by
  simp [extend]

@[simp] theorem extend_end (f : Fin k → Mark) (u v b) :
    extend f u v (atEnd k b) = if b then v else u := by
  cases b <;> simp [extend,atEnd]

theorem extend_next (f : Fin k → Mark) (h : ∀ i : Fin k, i.val = 0 → f i = A)
    (i : Fin k) :
    extend f A B (finRotate (k+2) (Fin.castAdd 2 i)) = f (finRotate k i) := by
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
    (h : ∀ i : Fin k, i.val = 0 → f i = A)
    (b : Bool) :
    extend f A B (finRotate (k+2) (atEnd k b)) = if b then A else B := by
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
  net (k := k+2) (by omega) (extend p ⟨d,0⟩ ⟨d+2,0⟩) (extend q A B)

theorem grow_old (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = A)
    (i : Fin k) (x y : Bool) :
    (grow hk p q d).label (Fin.castAdd 2 i,x,y) = (net hk p q).label (i,x,y) := by
  simp only [Network.label,Network.edge,Network.paint,Network.node,grow,net,extend_old,
    extend_next q h]

theorem grow_new (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = A)
    (b x y : Bool) :
    (grow hk p q d).label (atEnd k b,x,y) = (four (b,x,y)).plus d := by
  simp only [Network.label,Network.edge,Network.paint,Network.node,grow,net,extend_end,
    extend_after q hk h, four, Mark.plus, addMark]
  cases b <;> simp [Nat.add_assoc]

/-- Insert two vertices immediately before the start, preserving all old cells. -/
theorem grow_alloc {C : Type} {L : C → Mark} {d : ℕ} (hk : 3 ≤ k) (p q : Fin k → Mark)
    (h : ∀ i : Fin k, i.val = 0 → q i = A)
    (hL : Allocation (Sum.elim L (net hk p q).label) d) :
    Allocation (Sum.elim L (grow hk p q d).label) (d+4) := by
  let f : (C ⊕ Key k) ⊕ (Bool × Bool × Bool) → C ⊕ Key (k+2)
    | .inl (.inl a) => .inl a
    | .inl (.inr (i,x,y)) => .inr (Fin.castAdd 2 i,x,y)
    | .inr (b,x,y) => .inr (atEnd k b,x,y)
  apply (hL.stack four_alloc).transport f
  · rintro (a|⟨i,x,y⟩)
    · exact ⟨.inl (.inl a),rfl⟩
    by_cases hi : i.val < k
    · exact ⟨.inl (.inr (⟨i.val,hi⟩,x,y)),rfl⟩
    by_cases hi' : i.val = k
    · exact ⟨.inr (false,x,y), by simp [f,atEnd,Fin.ext_iff,hi']⟩
    have hu : i.val = k+1 := by omega
    exact ⟨.inr (true,x,y),by simp [f,atEnd,Fin.ext_iff,hu]⟩
  rintro ((a|⟨i,x,y⟩)|⟨b,x,y⟩)
  · rfl
  · exact grow_old _ _ _ _ h _ _ _
  exact grow_new _ _ _ _ h _ _ _

end Ports

end WernerHolevo
