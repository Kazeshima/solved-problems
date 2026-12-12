import SmallCoupling.Vacuum
import SmallCoupling.Index
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Projection

/-! The two parities and the kernel of the compressed first variation. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap
open scoped InnerProductSpace

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def parity (m : ℤ) := (Cycle.sector n m).sup L.cell

theorem included {s : Finset (ZMod n)} {m : ℤ} (h : Cycle.indep s)
    (k : Cycle.phase s = m) : L.cell s ≤ L.parity m :=
  Finset.le_sup (Cycle.selected.mpr ⟨h,k⟩)

theorem over_parity {W : Submodule ℂ V} {m : ℤ}
    (h : ∀ s, Cycle.indep s → Cycle.phase s = m → L.cell s ≤ W) : L.parity m ≤ W := by
  refine Finset.sup_le ?_
  intro s hs
  obtain ⟨a,b⟩ := Cycle.selected.mp hs
  exact h s a b

variable [FiniteDimensional ℂ V]

omit [NeZero n] in
theorem cells_rank (A : Finset (Finset (ZMod n))) :
    finrank ℂ ↥(A.sup L.cell) = A.card * finrank ℂ (L.cell ∅) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert s A h ih =>
    have o : A.sup L.cell ≤ (L.cell s)ᗮ := by
      refine Finset.sup_le fun t ht w hw => ?_
      apply (Submodule.mem_orthogonal _ _).mpr
      exact fun v hv => L.cell_orth (fun e : s = t => h (e.symm ▸ ht)) hv hw
    have e : L.cell s ⊓ A.sup L.cell = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      rintro v ⟨hv,hv'⟩
      exact inner_self_eq_zero.mp (((Submodule.mem_orthogonal _ _).mp (o hv')) v hv)
    have r := Submodule.finrank_sup_add_finrank_inf_eq (L.cell s) (A.sup L.cell)
    rw [e, L.cell_finrank s, ih] at r
    rw [Finset.sup_insert, Finset.card_insert_of_not_mem h, add_mul, one_mul, add_comm]
    simpa using r

theorem unequal [Nontrivial V] : finrank ℂ (L.parity 1) ≠ finrank ℂ (L.parity (-1)) := by
  rw [parity, parity, L.cells_rank, L.cells_rank]
  exact fun e => Cycle.imbalance (Nat.eq_of_mul_eq_mul_right L.cell_pos e)

theorem more [Nontrivial V] : ∃ m : ℤ, finrank ℂ (L.parity (-m)) < finrank ℂ (L.parity m) := by
  rcases lt_or_gt_of_ne L.unequal with a|a
  · exact ⟨-1, by rwa [neg_neg]⟩
  exact ⟨1,a⟩

end Chain
end SmallCoupling
