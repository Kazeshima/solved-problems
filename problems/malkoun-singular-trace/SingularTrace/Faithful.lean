import SingularTrace.Target

/-! # Faithfulness for the symmetric trace form -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι]
namespace Cubic
/-- The noncommutative cubic can be manipulated as a symmetric
trilinear form under the real trace. Symmetrize in the last two slots so
the expansion needs no assumptions on its arguments. -/
def T (A B C : Mat ι) := tr (A * B * C) + tr (A * C * B)

theorem sym12 (A B C : Mat ι) : T A B C = T B A C := by
  unfold T
  rw [mul_assoc A B C, tr_rot A (B * C), mul_assoc A C B, tr_rot A (C * B),
      mul_assoc C B A, tr_rot C (B * A), mul_assoc B A C]
  simp only [mul_assoc]
  ring

theorem sym23 (A B C : Mat ι) : T A B C = T A C B := by
  unfold T
  ring

theorem sub1 (A B C D : Mat ι) : T (A - B) C D = T A C D - T B C D := by
  simp only [T, sub_mul, tr_sub]
  ring
theorem sub2 (A B C D : Mat ι) : T A (B - C) D = T A B D - T A C D := by
  simp only [T, mul_sub, sub_mul, tr_sub]
  ring
theorem sub3 (A B C D : Mat ι) : T A B (C - D) = T A B C - T A B D := by
  simp only [T, mul_sub, sub_mul, tr_sub]
  ring
theorem add1 (A B C D : Mat ι) : T (A + B) C D = T A C D + T B C D := by
  simp only [T, add_mul, tr_add]
  ring
theorem add2 (A B C D : Mat ι) : T A (B + C) D = T A B D + T A C D := by
  simp only [T, mul_add, add_mul, tr_add]
  ring
theorem add3 (A B C D : Mat ι) : T A B (C + D) = T A B C + T A B D := by
  simp only [T, mul_add, add_mul, tr_add]
  ring

theorem scale1 (r : ℕ) (A B C : Mat ι) :
    T (r • A) B C = r * T A B C := by
  simp only [T, tr, smul_mul_assoc, trace_smul, Complex.re_nsmul]
  simp only [nsmul_eq_mul]
  ring
theorem scale2 (r : ℕ) (A B C : Mat ι) :
    T A (r • B) C = r * T A B C := by
  rw [sym12, scale1, sym12 B]
theorem scale3 (r : ℕ) (A B C : Mat ι) :
    T A B (r • C) = r * T A B C := by
  rw [sym23, scale2, sym23 A C]

theorem mixed {P N : Mat ι} (hp : P.IsHermitian) (hn : N.IsHermitian)
    (h : P * N = 0) (X : Mat ι) : T X P N = 0 := by
  have hn' : N * P = 0 := by
    simpa [conjTranspose_mul, hp.eq, hn.eq] using congrArg Matrix.conjTranspose h
  simp [T, mul_assoc, h, hn', tr]

/-- Vanishing of the real trace of a positive matrix forces the matrix to vanish. -/
theorem faithful [DecidableEq ι] {A : Mat ι} (ha : A.PosSemidef)
    (ht : tr A = 0) : A = 0 := by
  let e (i : ι) := (Pi.single i (1 : ℂ) : ι → ℂ)
  have he (i : ι) : star (e i) ⬝ᵥ (A *ᵥ e i) = A i i := by
    have hx : star (e i) = e i := by
      funext j
      by_cases hj : j = i <;> simp [e, Pi.single_apply, hj]
    rw [hx]
    simp [e, mulVec_single]
  have hi (i : ι) : 0 ≤ A i i := by rw [← he]; exact ha.2 _
  unfold tr trace at ht
  rw [Complex.re_sum] at ht
  have hr := Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => (Complex.nonneg_iff.mp (hi i)).1) |>.mp ht
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec, ← ha.dotProduct_mulVec_zero_iff, he]
  exact Complex.ext (hr i (Finset.mem_univ _)) (Complex.nonneg_iff.mp (hi i)).2.symm

theorem T_nonneg [DecidableEq ι] {A B : Mat ι} (ha : A.PosSemidef)
    (hb : B.IsHermitian) : 0 ≤ T A B B := by
  have h := tr_weighted ha B
  rw [hb.eq, ← mul_assoc] at h
  exact add_nonneg h h

theorem T_zero [DecidableEq ι] {A B : Mat ι} (ha : A.PosSemidef)
    (hb : B.IsHermitian) (ht : T A B B = 0) : B * A = 0 := by
  have hx : tr (Bᴴ * A * B) = 0 := by
    rw [hb.eq,mul_assoc,tr_rot B]
    unfold T at ht
    linarith
  have hz := faithful (ha.conjTranspose_mul_mul_same B) hx
  have e : A * B = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec, ← mulVec_mulVec, ← ha.dotProduct_mulVec_zero_iff, star_mulVec,
        ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hz, zero_mulVec, dotProduct_zero]
  simpa only [conjTranspose_mul,hb.eq,ha.1.eq,conjTranspose_zero] using congrArg conjTranspose e

end Cubic
end
end SingularTrace
