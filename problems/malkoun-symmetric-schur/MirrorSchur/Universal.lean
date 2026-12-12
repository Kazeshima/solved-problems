import MirrorSchur.Triple

/-! Universal bounds, including the quadratic comparison in the final paragraph of the question. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def K : ℝ := 5 / (2 * Real.sqrt 6)
theorem K_pos : 0 < K := by unfold K; positivity

theorem K_sq : K^2 = 25/24 := by
  unfold K
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem scale_eq : (K : ℂ) * 2 * ↑(Real.sqrt 6) = 5 := by
  have h : K * 2 * Real.sqrt 6 = 5 := by unfold K; field_simp; ring
  exact_mod_cast h

variable {A B D : Mat ι}

theorem upper (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    ((K : ℂ) • L A B D + R A B D).PosSemidef := by
  have h := scale_psd (form a b d (Real.sqrt 6)) (c := K*2) (by exact mul_nonneg K_pos.le (by norm_num))
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_right_comm, smul_add, smul_smul _ (↑(Real.sqrt 6) : ℂ), scale_eq] at h
  rw [L, R, smul_smul]
  exact h

theorem lower (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    ((K : ℂ) • L A B D - R A B D).PosSemidef := by
  have h := scale_psd (form a b d (-Real.sqrt 6)) (c := K*2) (by exact mul_nonneg K_pos.le (by norm_num))
  rw [← Complex.ofReal_pow, neg_sq, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_right_comm, smul_add, smul_smul _ (↑(-Real.sqrt 6) : ℂ),
    Complex.ofReal_neg, mul_neg, scale_eq, neg_smul] at h
  rw [L, R, smul_smul, sub_eq_add_neg]
  exact h

theorem absolute_spectrum (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) (k : ℕ) :
    esymm (fun i => |(r_herm a.1 b.1 d.1).eigenvalues i|) k ≤ K^k * e (L A B D) k := by
  rw [← e_smul]
  exact sandwich _ (upper a b d) (lower a b d) k

theorem cubic (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) (k : ℕ) :
    |e (R A B D) k| ≤ K^k * e (L A B D) k :=
  (e_abs (r_herm a.1 b.1 d.1) k).trans (absolute_spectrum a b d k)

omit [DecidableEq ι] in
theorem quad_herm (a : A.IsHermitian) (b : B.IsHermitian) : (A*B+B*A).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, a.eq, b.eq, add_comm]

theorem quadratic (a : A.IsHermitian) (b : B.IsHermitian) (k : ℕ) :
    esymm (fun i => |(quad_herm a b).eigenvalues i|) k ≤ e (A^2+B^2) k := by
  apply sandwich
  · have h := posSemidef_conjTranspose_mul_self (A+B)
    rw [(a.add b).eq] at h
    convert h using 1
    noncomm_ring
  · have h := posSemidef_conjTranspose_mul_self (A-B)
    rw [(a.sub b).eq] at h
    convert h using 1
    noncomm_ring

theorem quadratic_signed (a : A.IsHermitian) (b : B.IsHermitian) (k : ℕ) :
    |e (A*B+B*A) k| ≤ e (A^2+B^2) k :=
  (e_abs (quad_herm a b) k).trans (quadratic a b k)

end
end MirrorSchur
