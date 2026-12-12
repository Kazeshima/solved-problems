import SparseWH.Loom
import SparseWH.Positions

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

namespace Certificate

open Plan

/-- Each layer permutation and its inverse are stored with five bits per
    value. The final field selects a covering layer for each ordered edge. -/
structure Data (m : ℕ) where
  slot : ℕ
  back : ℕ
  which : ℕ

abbrev count (m : ℕ) := 12*m+3
abbrev rows (m : ℕ) := 6*m+2
abbrev A (m : ℕ) := Fin (2*m)
abbrev F (m : ℕ) := Fin (12*m)
abbrev Whole (m : ℕ) := X ⊕ F m

def key {m} : Whole m → ℕ
  | .inl x => 12*m+x.val
  | .inr y => y.val

def read (n c i j : ℕ) := (c >>> (5*(i*n+j))) % 32
def aligned (m a b : ℕ) := a=b ∨ a<12*m ∧ b<12*m
def good (m q a b : ℕ) := if a<12*m then joined (3*m) a b
  else 12*m≤b ∧ (q<4*m ∨ 6*m≤q ∨ a=b)

instance (m a b : ℕ) : Decidable (aligned m a b) := by unfold aligned;infer_instance
instance (m q a b : ℕ) : Decidable (good m q a b) := by unfold good;infer_instance

variable {m : ℕ}

namespace Data

variable (D : Data m)

def pos (q a : ℕ) := read (count m) D.slot q a

def check :=
  (∀ q : Fin (rows m), ∀ a : Fin (count m),
    let p := D.pos q.val a.val
    p < count m ∧ read (count m) D.back q.val p = a.val) ∧
  (∀ i : A m, ∀ a : Fin (count m),
    aligned m (D.pos (2*i.val+1) a.val) (D.pos (2*i.val) a.val)) ∧
  (∀ t : Bool, ∀ a : Fin (count m),
    let p := D.pos (6*m+t.toNat) a.val
    if a.val < 12*m then p < 12*m else p = a.val) ∧
  (∀ x y : Fin (count m),
    let q := read (count m) D.which x.val y.val
    q < rows m ∧ good m q (D.pos q x.val) (D.pos q y.val))

end Data

theorem bound (x : Whole m) : key x < count m := by
  rcases x with x|x <;> simp only [key,count] <;> omega

theorem inject : Function.Injective (key (m:=m)) := by
  rintro (a|a) (b|b) h <;> simp only [key] at h <;> simp [Fin.ext_iff] <;> omega

def square (m p : ℕ) (h : p < 12*m) : Fin (3*m) × Loops.Square.X :=
  (⟨p/4,by omega⟩,bit (p/2),bit p)

def place (m p : ℕ) (h : p < count m) : Color (Fin (3*m)) :=
  if ha : p<12*m then .inr (square m p ha) else .inl ⟨p-12*m,by unfold count at h;omega⟩

theorem square_inj {x y : ℕ} (h : x<12*m) (g : y<12*m) (e : square m x h = square m y g) :
    x=y := by
  simp [square,Fin.ext_iff,bit] at e
  omega

theorem place_inj {x y : ℕ} (h : x<count m) (g : y<count m)
    (e : place m x h = place m y g) : x=y := by
  unfold place at e
  split_ifs at e <;> simp [Fin.ext_iff] at e
  · exact square_inj _ _ e
  omega

theorem labels {x y : ℕ} (h : x<count m) (g : y<count m) (e : aligned m x y) :
    label (place m x h) = label (place m y g) := by
  rcases e with rfl|⟨hx,hy⟩
  · rfl
  rw [place,place,dif_pos hx,dif_pos hy]
  rfl

theorem use {q x y : ℕ} (h : x<count m) (g : y<count m) (t : Bool)
    (ht : t=true ↔ q<4*m ∨ 6*m≤q) (e : good m q x y) :
    edge _ t (place m x h) (place m y g) := by
  simp only [good,joined,show 4*(3*m)=12*m by omega] at e
  unfold place
  split_ifs at * <;> cases t <;>
    simp [edge,disjoint,copies,Blocks.cross,square,Fin.ext_iff,joined] at * <;>
      first | omega | exact e

end Certificate

end Triad

end SparseWH
