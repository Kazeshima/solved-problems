import WernerHolevo.Routes

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! The two lifts of a nonzero residue modulo r occur in opposite
    halves of a shortened Walecki path. -/

namespace Zig

abbrev Z (r : ℕ) := ZMod (2*r)

variable {r : ℕ}

def shift (r : ℕ) (b : Bool) : Z r := if b then r else 0
def point (i : Fin r) (b : Bool) : Z r := (i.val : Z r) + shift r b

theorem twice (r : ℕ) : (r:Z r)+r=0 := by
  rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]

theorem flip (r : ℕ) (b : Bool) : shift r b + r = shift r (!b) := by
  cases b <;> simp [shift,twice]

theorem cover [NeZero (2*r)] (x : Z r) : ∃ i b, x = point i b := by
  have hx : x.val < 2*r := ZMod.val_lt _
  by_cases h : x.val<r
  · exact ⟨⟨x.val,h⟩,false,by simp [point,shift]⟩
  refine ⟨⟨x.val-r,by omega⟩,true,?_⟩
  change x = (↑(x.val-r):Z r)+↑r
  rw [← Nat.cast_add,Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]

/-- Sequence -1, 1, -2, 2, ... -/
def q (r j : ℕ) : Z r :=
  if j%2=0 then -↑(j/2+1) else ↑(j/2+1)

theorem jump (r j : ℕ) :
    q r (j+1) = q r j + ↑(j+2) ∨ q r j = q r (j+1) + ↑(j+2) := by
  by_cases h : j%2=0
  · left
    simp only [q,if_pos h,if_neg (show (j+1)%2 ≠ 0 by omega)]
    rw [eq_neg_add_iff_add_eq, ← Nat.cast_add]
    congr 1
    omega
  right
  simp only [q,if_neg h,if_pos (show (j+1)%2 = 0 by omega)]
  rw [eq_neg_add_iff_add_eq, ← Nat.cast_add]
  congr 1
  omega

theorem path_cover [NeZero (2*r)] (x : Z r) :
    (∃ b, x = shift r b) ∨ ∃ j b, j < r-1 ∧ x = q r j + shift r b := by
  obtain ⟨i,b,rfl⟩ := cover x
  by_cases hi : i.val=0
  · exact Or.inl ⟨b,by simp [point,hi]⟩
  right
  by_cases h : 2*i.val<r
  · refine ⟨2*i.val-1,b,by omega,?_⟩
    rw [point,q,if_neg (show (2*i.val-1)%2 ≠ 0 by omega),
      show (2*i.val-1)/2+1=i.val by omega]
  refine ⟨2*(r-i.val)-2,!b,by omega,?_⟩
  rw [point,q,if_pos (show (2*(r-i.val)-2)%2=0 by omega),
    show (2*(r-i.val)-2)/2+1=r-i.val by omega,
    Nat.cast_sub i.isLt.le,← flip]
  abel

end Zig

end SparseWH
