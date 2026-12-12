import SingularTrace.Polar

/-! # A unitary test attaining the nuclear norm of the cubic product -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C : Mat ι} {v : ι → ℂ}

omit [DecidableEq ι] in
private theorem split_sum (a : A.PosSemidef) (b : B.PosSemidef) (h : (A+B) *ᵥ v = 0) :
    A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  have hh := ((a.add b).dotProduct_mulVec_zero_iff v).mpr h
  rwa [add_mulVec, dotProduct_add, add_eq_zero_iff_of_nonneg (a.2 v) (b.2 v),
    a.dotProduct_mulVec_zero_iff, b.dotProduct_mulVec_zero_iff] at hh

private theorem sq_zero (a : A.PosSemidef) : (A^2) *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  simpa only [a.1.eq, sq] using conjTranspose_mul_self_mulVec_eq_zero A v

theorem same_kernel (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    sumM A B C *ᵥ v = 0 ↔ squares A B C *ᵥ v = 0 := by
  constructor
  · intro h
    obtain ⟨hab,hc⟩ := split_sum (a.add b) c h
    obtain ⟨ha,hb⟩ := split_sum a b hab
    rw [squares, add_mulVec, add_mulVec, (sq_zero a).mpr ha, (sq_zero b).mpr hb,
        (sq_zero c).mpr hc, add_zero, add_zero]
  · intro h
    obtain ⟨hab,hc⟩ := split_sum ((a.pow 2).add (b.pow 2)) (c.pow 2) h
    obtain ⟨ha,hb⟩ := split_sum (a.pow 2) (b.pow 2) hab
    rw [sumM, add_mulVec, add_mulVec, (sq_zero a).mp ha, (sq_zero b).mp hb,
        (sq_zero c).mp hc, add_zero, add_zero]

theorem prod_kernel (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (P : Mat ι) (h : prodM A B C * P = 0) : (prodM A B C)ᴴ * P = 0 := by
  have hs : (sumM A B C).IsHermitian := ((a.add b).add c).1
  have ht : (squares A B C).IsHermitian := (((a.pow 2).add (b.pow 2)).add (c.pow 2)).1
  have aux (w : ι → ℂ) (hw : prodM A B C *ᵥ w = 0) : (prodM A B C)ᴴ *ᵥ w = 0 := by
    rw [prodM, ← mulVec_mulVec] at hw
    have e := (same_kernel a b c).mp hw
    rw [mulVec_mulVec] at e
    have t : squares A B C *ᵥ w = 0 := by
      rw [← conjTranspose_mul_self_mulVec_eq_zero, ht.eq]
      exact e
    rw [prodM, conjTranspose_mul, hs.eq, ← mulVec_mulVec, (same_kernel a b c).mpr t, mulVec_zero]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, zero_mulVec]
  apply aux
  rw [mulVec_mulVec, h, zero_mulVec]

theorem attains (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    ∃ W : Uni ι, tr (prodM A B C * (W : Mat ι)) = nuclear (prodM A B C) := by
  obtain ⟨W,hw⟩ := polar (prod_kernel a b c)
  exact ⟨W, by rw [tr_rot, hw, nuclear_eq]⟩

theorem lhs_psd (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    (lhs A B C).PosSemidef := by
  have e : (cubes A B C).PosSemidef := ((a.pow 3).add (b.pow 3)).add (c.pow 3)
  exact (pos_int_scale e 6).add (((a.add b).add c).pow 3)

theorem rhs_nuclear (A B C : Mat ι) :
    nuclear (rhs A B C) = 5 * nuclear (prodM A B C) := by
  simpa only [Nat.cast_ofNat] using nuclear_scale (prodM A B C) 5

end
end SingularTrace
