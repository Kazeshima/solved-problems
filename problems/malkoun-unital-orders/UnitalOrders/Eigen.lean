import UnitalOrders.Support
import UnitalOrders.Permute
import SingularTrace.Attain
import SingularTrace.Diagonal

/-! # Positivity and the change of eigenbasis -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
theorem left_positive (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) : (lhs A B C).PosDef := by
  rw [lhs,e,one_pow,add_comm]
  exact PosDef.one.add_posSemidef
    (pos_int_scale (((a.pow 3).add (b.pow 3)).add (c.pow 3)) 6)

theorem right_positive (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) : (rhs A B C).PosDef := by
  have v : (squares A B C).PosSemidef := ((a.pow 2).add (b.pow 2)).add (c.pow 2)
  have f : (squares A B C).PosDef := by
    refine ⟨v.1,fun t ht => (v.2 t).lt_of_ne' ?_⟩
    intro h
    have z := (same_kernel a b c).mpr ((v.dotProduct_mulVec_zero_iff t).mp h)
    rw [e,one_mulVec] at z
    exact ht z
  rw [rhs,prodM,e,one_mul]
  have z : (5:ℤ) • squares A B C = squares A B C + (4:ℤ) • squares A B C := by abel
  rw [z]
  exact f.add_posSemidef (pos_int_scale v 4)

def mix (V : Uni ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Complex.normSq ((V : Mat ι) i j)

theorem mix_stochastic (V : Uni ι) : mix V ∈ doublyStochastic ℝ ι := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Mat ι => (M i i).re)
      (show (V : Mat ι) * star (V : Mat ι) = 1 from V.2.2)
    simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,conjTranspose_apply,
      Complex.star_def,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,one_apply_eq,
      Complex.one_re,mix,of_apply] using h
  · intro i
    have h := congrArg (fun M : Mat ι => (M i i).re)
      (show star (V : Mat ι) * (V : Mat ι) = 1 from V.2.1)
    have aux (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,conjTranspose_apply,
      aux,Complex.re_sum,Complex.ofReal_re,one_apply_eq,Complex.one_re,mix,of_apply] using h

theorem mix_diag (V : Uni ι) (q : ι → ℝ) (i : ι) :
    (((V : Mat ι) * diagR q * star (V : Mat ι)) i i).re = ∑ j, mix V i j * q j := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagR,Matrix.mul_diagonal,mul_right_comm,Matrix.star_eq_conjTranspose,
    conjTranspose_apply,Complex.star_def,Complex.mul_conj]
  simp [mix]

theorem change_basis {M : Mat ι} (h : M.IsHermitian) (i : ι) :
    (M i i).re = ∑ j, mix h.eigenvectorUnitary i j * h.eigenvalues j := by
  have z : M = (h.eigenvectorUnitary : Mat ι) * diagR h.eigenvalues *
      star (h.eigenvectorUnitary : Mat ι) := h.spectral_theorem
  conv_lhs => rw [z]
  exact mix_diag _ _ _

end
end UnitalOrders
