import SingularTrace.Exact
import SingularTrace.Attain
import SingularTrace.Identity

/-! # Sharp first-order comparison, stability and all equality cases -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C : Mat ι}

/-- The trace gap in the original comparison controls the nuclear norm
gap even if the three positive semidefinite inputs are singular. -/
theorem stability (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    0 ≤ tr (lhs A B C) - 5 * tr (prodM A B C) ∧
    tr (lhs A B C) - 5 * tr (prodM A B C) ≤ 5 * (nuclear (lhs A B C) - nuclear (rhs A B C)) := by
  obtain ⟨W, hw⟩ := attains a b c
  have t := gap_nonneg (1 : Uni ι) a b c
  have q := gap_nonneg W a b c
  change 0 ≤ 4 * tr (lhs A B C) + 5 * tr (prodM A B C) -
    25 * tr (prodM A B C * (1 : Mat ι)) at t
  rw [mul_one] at t
  rw [gap, hw] at q
  rw [nuclear_psd (lhs_psd a b c), rhs_nuclear]
  constructor <;> linarith only [t,q]

/-- Malkoun's singular-value conjecture at order one. -/
theorem first_order (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    (∑ i, singularValues (rhs A B C) i) ≤ ∑ i, singularValues (lhs A B C) i := by
  obtain ⟨hp,hq⟩ := stability a b c
  change nuclear (rhs A B C) ≤ nuclear (lhs A B C)
  linarith only [hp,hq]

/-- The gap vanishes exactly for the four orthogonal summands. -/
theorem equality (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    nuclear (lhs A B C) = nuclear (rhs A B C) ↔ SchurBlocks A B C := by
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := stability a b c
    exact Cubic.decompose a b c (by linarith only [h,hp,hq])
  · intro h
    rw [h.identity]

theorem matrix_equality (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    nuclear (lhs A B C) = nuclear (rhs A B C) ↔ lhs A B C = rhs A B C :=
  ⟨fun h => ((equality a b c).mp h).identity, congrArg nuclear⟩

/-- No factor exceeding five works, even for one-by-one strictly
positive matrices. -/
theorem sharp {r : ℝ} (h : ∀ A B C : Mat (Fin 1),
    A.PosDef → B.PosDef → C.PosDef → r * nuclear (prodM A B C) ≤ nuclear (lhs A B C)) :
    r ≤ 5 := by
  let I : Mat (Fin 1) := 1
  have hi : I.PosDef := PosDef.one
  have g : SchurBlocks I I I :=
    ⟨I+I,0,0,0,hi.posSemidef.add hi.posSemidef,PosSemidef.zero,PosSemidef.zero,
      PosSemidef.zero,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
  have v := h _ _ _ hi hi hi
  rw [g.identity, rhs_nuclear] at v
  have hp : 0 < nuclear (prodM I I I) := by
    have e : prodM I I I = (9 : ℤ) • I := by
      simp only [prodM,sumM,squares,I,one_pow,add_mul,mul_add,mul_one]
      abel
    have pos : ((9 : ℤ) • I).PosSemidef := pos_int_scale hi.posSemidef 9
    rw [e, nuclear_psd pos, tr_int]
    norm_num [tr, I]
  exact le_of_mul_le_mul_right v hp

end
end SingularTrace
