import SmallCoupling.Flow
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Uniform first- and second-order remainders for a conjugated operator. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Set

variable {K : Op V}

theorem rotate_first (h : star K = -K) (a : Op V) {t : ℝ} (ht : 0 ≤ t) :
    ‖rotate K a t - a‖ ≤ ‖comm a K‖ * t := by
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (f := rotate K a) (f' := rotate K (comm a K))
    (fun s _ => (rotate_derivative K a s).hasDerivWithinAt)
    (fun s _ => rotate_le h (comm a K) s) t ⟨ht, le_rfl⟩
  rwa [rotate_zero, sub_zero] at b

theorem rotate_second (h : star K = -K) (a : Op V) :
    ‖rotate K a 1 - a - comm a K‖ ≤ ‖comm (comm a K) K‖ / 2 := by
  let c := ‖comm (comm a K) K‖
  let F : ℝ → Op V := fun t => rotate K a t - a - t • comm a K
  let G : ℝ → Op V := fun t => rotate K (comm a K) t - comm a K
  have d : ∀ t, HasDerivAt F (G t) t := by
    intro t
    have e : HasDerivAt (fun s : ℝ => s • comm a K) (comm a K) t := by
      simpa using (hasDerivAt_id' t).smul_const (comm a K)
    exact ((rotate_derivative K a t).sub_const a).sub e
  have j : ∀ t, HasDerivAt (fun s : ℝ => c/2 * s^2) (c*t) t := by
    intro t
    convert (hasDerivAt_pow 2 t).const_mul (c/2) using 1
    norm_num
    ring
  have b := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := F) (f' := G) (B := fun s => c/2*s^2) (B' := fun t => c*t)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt) (by simp [F, rotate_zero])
    j (fun x hx => rotate_first h _ hx.1) (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa only [F, c, one_smul, one_pow, mul_one] using b

omit [CompleteSpace V] in
theorem comm_rsmul (a K : Op V) (g : ℝ) : comm a (g • K) = g • comm a K := by
  simp only [comm, mul_smul_comm, smul_mul_assoc, smul_sub]

omit [CompleteSpace V] in
theorem comm_lsmul (a K : Op V) (g : ℝ) : comm (g • a) K = g • comm a K := by
  simp only [comm, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem skew_mul (h : star K = -K) (g : ℝ) : star (g • K) = -(g • K) := by
  rw [star_smul, star_trivial, h, smul_neg]

theorem rotate_remainder (h : star K = -K) (a b : Op V) (g : ℝ) :
    ‖rotate (g • K) (a + g • b) 1 - (a + g • (b + comm a K))‖ ≤
      g^2 * (‖comm (comm a K) K‖/2 + ‖comm b K‖) := by
  have f := rotate_first (skew_mul h g) b (t := 1) zero_le_one
  rw [mul_one, comm_rsmul, norm_smul g (comm b K), Real.norm_eq_abs] at f
  have j := rotate_second (skew_mul h g) a
  rw [comm_rsmul a, comm_rsmul, comm_lsmul, smul_smul, ← sq, norm_smul (g^2) (comm (comm a K) K),
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at j
  have decomp : rotate (g • K) (a + g • b) 1 - (a + g • (b + comm a K)) =
      (rotate (g • K) a 1 - a - g • comm a K) + g • (rotate (g • K) b 1 - b) := by
    simp only [rotate, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
    abel
  rw [decomp]
  apply (norm_add_le _ _).trans
  rw [norm_smul g (rotate (g • K) b 1 - b), Real.norm_eq_abs]
  exact (add_le_add j (mul_le_mul_of_nonneg_left f (abs_nonneg g))).trans_eq (by
    rw [← mul_assoc |g|, ← sq, sq_abs]
    ring)

end SmallCoupling
