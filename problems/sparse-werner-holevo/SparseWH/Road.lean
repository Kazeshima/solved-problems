import SparseWH.Zig
import SparseWH.Tracks

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Zig

variable {r : ℕ}

abbrev Length (r : ℕ) := 2*r-1

def site (i : Fin r) (b : Bool) (j : ℕ) := point i b + q r j

def path (i : Fin r) (p : Fin (Length r)) : Option (Z r) :=
  if p.val=0 then none
  else if p.val<r then some (site i false (p.val-1))
  else some (site i true (2*r-2-p.val))

def pos {j : ℕ} (hj : j < r-1) (b : Bool) : Fin (Length r) :=
  ⟨if b then 2*r-2-j else j+1, by unfold Length; split <;> omega⟩

theorem path_pos (i : Fin r) {j : ℕ} (hj : j < r-1) (b) :
    path i (pos hj b) = some (site i b j) := by
  cases b <;> simp only [path,pos,Bool.false_eq_true,↓reduceIte]
  · rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  rw [if_neg (by omega),if_neg (by omega),show 2*r-2-(2*r-2-j)=j by omega]

theorem path_start (i : Fin r) (h : 2 ≤ r) :
    path i ⟨0,by unfold Length;omega⟩ = none := by simp [path]

def row (hr : 5 ≤ r) (i : Fin r) : Route (Option (Z r)) where
  hole b := some (point i b)
  k := Length r
  hk := by unfold Length; omega
  path := path i
  rest := Outside.empty _

variable [NeZero (2*r)]

theorem full (hr : 5 ≤ r) (i : Fin r) : (row hr i).Full where
  amount := by
    change 2 + Length r + Fintype.card Empty = _
    simp [Z,ZMod.card,Length]
    omega
  spreads := by
    rintro (_|x)
    · exact Or.inr (Or.inl ⟨(⟨0,by unfold Length;omega⟩:Fin (Length r)),path_start i (by omega)⟩)
    rcases path_cover (x-(i.val:Z r)) with ⟨b,hb⟩|⟨j,b,hj,hb⟩
    · refine Or.inl ⟨b,congrArg some ?_⟩
      change point i b = x
      rw [point,← hb]
      abel
    refine Or.inr (Or.inl ⟨pos hj b,?_⟩)
    change path i _ = _
    rw [path_pos]
    apply congrArg some
    rw [site,point,add_assoc,add_comm (shift r b),← hb]
    abel

omit [NeZero (2*r)] in
theorem ready (hr : 5 ≤ r) (i : Fin r) : Prepared (row hr i) :=
  ⟨Bow.packed (k := Length r) (by unfold Length; omega) (by unfold Length; omega),
    Slim.empty (V := Empty × Bool) (fun _ _ => False)⟩

end Zig

end SparseWH
