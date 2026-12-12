import MirrorSchur.Universal
import TraceSchur.Cubic

/-! Order one reduces to the cubic trace Schur inequality. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TraceSchur (tr tr_rot tr_star tr_add tr_sub schur schur_one)

theorem e_trace (M : Mat ι) : e M 1 = tr M := by
  rw [e_eq, powersetCard_one, sum_map, tr, trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (minor M {i}).det.re = (M i i).re
  rw [det_eq_elem_of_card_eq_one (by simp) (⟨i, by simp⟩ : ↥({i} : Finset ι))]
  rfl

omit [DecidableEq ι] in
theorem rotate_tr (A B D : Mat ι) : tr (A * (B * D)) = tr (B * (D * A)) := by
  rw [tr_rot, mul_assoc]

omit [DecidableEq ι] in
theorem reverse_tr {A B D : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (d : D.IsHermitian) : tr (A * (B * D)) = tr (A * (D * B)) := by
  rw [← tr_star, conjTranspose_mul, conjTranspose_mul, a.eq, b.eq, d.eq, tr_rot]

omit [DecidableEq ι] in
theorem tr_scale (A : Mat ι) (x : ℝ) : tr ((x:ℂ) • A) = x * tr A := by
  rw [tr, tr, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem trace_difference {A B D : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (d : D.IsHermitian) : e (L A B D) 1 - e (R A B D) 1 = 4 * tr (schur 1 A B D) := by
  rw [e_trace, e_trace, L, R, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_ofNat (n := 5), ← Complex.ofReal_ofNat (n := 6), tr_scale, tr_add,
    tr_scale, tr_scale]
  simp only [S, T, U, schur, pow_succ _ 2, sq, pow_one, add_mul, mul_add, mul_sub, sub_mul,
    tr_add, tr_sub, mul_assoc]
  simp only [rotate_tr, reverse_tr a b d, reverse_tr b d a, reverse_tr d a b]
  rw [reverse_tr a b a, reverse_tr a d a, reverse_tr b d b]
  ring

theorem order_one {A B D : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef)
    (d : D.PosSemidef) : e (R A B D) 1 ≤ e (L A B D) 1 := by
  apply sub_nonneg.mp
  rw [trace_difference a.1 b.1 d.1]
  exact mul_nonneg (by norm_num) (schur_one a b d)

end
end MirrorSchur
