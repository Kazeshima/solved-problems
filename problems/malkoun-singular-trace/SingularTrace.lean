import SingularTrace.First
import SingularTrace.Obstruction
import SingularTrace.Projectors
import SingularTrace.Crossing

/-! # The singular-value comparison for projections of arbitrary ranks -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Projected
open MirrorSchur (rotate)

private theorem values_ordered {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ 3) (hy : 0 ≤ y)
    (hx' : gval x < fval x) (hy' : fval y < gval y) :
    fval x ≤ fval y := by
  have fac (u : ℝ) : fval u - gval u = u * (u-2) * (u-3) := by
    unfold fval gval
    ring
  have a : x ≤ 2 := by
    by_contra! r
    have e := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (sub_nonneg.mpr r.le)) (sub_nonpos.mpr h)
    rw [← fac] at e
    exact (not_le_of_gt (sub_pos.mpr hx')) e
  have b : 2 ≤ y := by
    by_contra! r
    have e := mul_nonneg hy (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr r.le) (sub_nonpos.mpr (show y ≤ 3 by linarith)))
    rw [← mul_assoc, ← fac] at e
    exact (not_le_of_gt (sub_neg.mpr hy')) e
  exact add_le_add (mul_le_mul_of_nonneg_left (a.trans b) (by norm_num : (0:ℝ) ≤ 6))
    (pow_le_pow_left₀ hx (a.trans b) 3)

/-- All orders, including the determinant, for three orthogonal projections
of arbitrary ranks. There is no pairwise orthogonality assumption. -/
theorem projections {A B C : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (ha : A^2 = A) (hb : B^2 = B) (hc : C^2 = C) (k : ℕ) :
    singularSum (rhs A B C) k ≤ singularSum (lhs A B C) k := by
  let S := sumM A B C
  have hs : S.PosSemidef := (a.add b).add c
  let d := hs.1.eigenvalues
  let V := hs.1.eigenvectorUnitary
  have hV : rotate V S = diagonal (fun i => (d i : ℂ)) :=
    hs.1.star_mul_self_mul_eq_diagonal
  have hd : ∀ i, 0 ≤ d i := hs.eigenvalues_nonneg
  have hu := upper a b c ha hb hc rfl hV
  obtain ⟨hl,hr⟩ := polynomial_forms ha hb hc (show S = sumM A B C from rfl)
  have ex : rotate V (lhs A B C) = diagonal (fun i => (fval (d i) : ℂ)) :=
    by rw [hl]; exact rotated_left hV
  have ey : rotate V (rhs A B C) = diagonal (fun i => (gval (d i) : ℂ)) :=
    by rw [hr]; exact rotated_right hV
  have hp : (rhs A B C).PosSemidef := by
    rw [hr]
    exact pos_int_scale (hs.pow 2) 5
  have hfirst := (stability a b c).1
  have total : (∑ i, gval (d i)) ≤ ∑ i, fval (d i) := by
    rw [← rotated_trace V ey, ← rotated_trace V ex, rhs, tr_int, Int.cast_ofNat]
    exact sub_nonneg.mp hfirst
  rw [rotated_sum V hp ey, rotated_sum V (lhs_psd a b c) ex]
  exact Coeff.crossing (fun i => add_nonneg
    (mul_nonneg (by norm_num) (hd i)) (pow_nonneg (hd i) _))
    (fun i => mul_nonneg (by norm_num) (sq_nonneg _)) total
    (fun i j => values_ordered (hd i) (hu i) (hd j)) k

/-- Order one for arbitrary positive semidefinite inputs in the same notation. -/
theorem unrestricted {A B C : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    singularSum (rhs A B C) 1 ≤ singularSum (lhs A B C) 1 := by
  rw [singularSum_one,singularSum_one]
  exact first_order a b c

end
end SingularTrace
