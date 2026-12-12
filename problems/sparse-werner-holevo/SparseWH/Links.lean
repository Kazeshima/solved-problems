import SparseWH.Moves

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Zig

variable {r : ℕ} [NeZero (2*r)]

theorem short (hr : 2 ≤ r) (x y : Z r) {d : ℕ} (hl : 1 ≤ d) (hu : d ≤ r)
    (h : y=x+↑d) : y=x+1 ∨ ∃ i, Near (path i) (some x) (some y) := by
  subst y
  by_cases hd : d=1
  · simp [hd]
  right
  by_cases he : d=r
  · subst d
    exact bridge hr x
  exact distance x d (by omega) (by omega)

theorem links (hr : 2 ≤ r) (x y : Z r) (hne : x ≠ y) :
    y=x+1 ∨ x=y+1 ∨ ∃ i, Near (path i) (some x) (some y) := by
  let d := (y-x).val
  have hd : d < 2*r := ZMod.val_lt _
  have hx : y=x+↑d := by
    unfold d
    rw [ZMod.natCast_zmod_val]
    abel
  have hu : d ≠ 0 := by
    intro h
    exact hne (by simpa [h] using hx.symm)
  by_cases h : d ≤ r
  · exact (short hr x y (by omega) h hx).imp_right Or.inr
  have hy : x=y+↑(2*r-d) := by
    rw [hx,add_assoc, ← Nat.cast_add,Nat.add_sub_of_le hd.le,
      ZMod.natCast_self,add_zero]
  rcases short hr y x (d := 2*r-d) (by omega) (by omega) hy with he|⟨i,hi⟩
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr ⟨i,hi.symm⟩)

def clock (r : ℕ) [NeZero (2*r)] : Z r ≃ Fin (2*r) where
  toFun x := ⟨x.val,ZMod.val_lt _⟩
  invFun x := ↑x.val
  left_inv _ := ZMod.natCast_zmod_val _
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

theorem clock_next (x : Z r) : finRotate (2*r) (clock r x) = clock r (x+1) := by
  apply (clock r).symm.injective
  rw [Equiv.symm_apply_apply]
  change ((↑(finRotate (2*r) (clock r x)).val : Z r)) = _
  rw [Ports.turn_val]
  split
  · change ((↑(x.val+1) : Z r)) = _
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  rename_i h
  have he : x.val+1=2*r := by
    have := ZMod.val_lt x
    change ¬x.val+1<2*r at h
    omega
  rw [Nat.cast_zero,← ZMod.natCast_zmod_val x,← Nat.cast_one (R := Z r),← Nat.cast_add,he,
    ZMod.natCast_self]

end Zig

end SparseWH
