import MirrorSchur.Approach

/-! Decomposing a real positive semidefinite matrix into real squares. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def coords (f : ℂ → ℝ) (X : Mat (Fin n)) : Mat (Fin n) :=
  X.map (fun x => (f x : ℂ))

theorem coords_real (f : ℂ → ℝ) (X : Mat (Fin n)) : isReal (coords f X) := by
  intro i j
  simp [coords]

theorem real_squares {A : Mat (Fin n)} (a : A.PosSemidef) (r : isReal A) :
    ∃ B D : Mat (Fin n), isReal B ∧ isReal D ∧ A = Bᴴ * B + Dᴴ * D := by
  obtain ⟨X,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp a
  refine ⟨coords Complex.re X, coords Complex.im X, coords_real _ _, coords_real _ _, ?_⟩
  ext i j
  apply Complex.ext
  · simp only [Matrix.mul_apply, add_apply, Complex.add_re, Complex.re_sum, conjTranspose_apply,
      Complex.star_def, coords, Matrix.map_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib]
  rw [r i j]
  simp [coords, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Complex.star_def]

end
end MirrorSchur
