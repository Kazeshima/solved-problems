import UnitalOrders.Supported

/-! # The unital problem at every order -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open SingularTrace.Coeff
theorem spectral_elt (h : X.PosDef) (k : ℕ) :
    singularSum X k = elt univ k h.1.eigenvalues := by
  rw [singularSum_psd h.posSemidef,MirrorSchur.spectrum h.1]
  rfl

/-- All orders, for complex positive semidefinite inputs summing to the identity. -/
theorem unital (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : A+B+C = 1) (k : ℕ) :
    singularSum (rhs A B C) k ≤ singularSum (lhs A B C) k := by
  have l := left_positive a b c e
  have r := right_positive a b c e
  rw [spectral_elt r,spectral_elt l]
  exact (spectral_support a b c e).orders l.eigenvalues_pos r.eigenvalues_pos k

theorem unital_eigenvalues (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : A+B+C = 1) (k : ℕ) :
    MirrorSchur.e (rhs A B C) k ≤ MirrorSchur.e (lhs A B C) k := by
  rw [← singularSum_psd (right_positive a b c e).posSemidef,← singularSum_psd (lhs_psd a b c)]
  exact unital a b c e k

theorem unital_strict (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : A+B+C = 1) {k : ℕ} (hk : k+1 ≤ Fintype.card ι)
    (hn : tr (rhs A B C) ≠ tr (lhs A B C)) :
    singularSum (rhs A B C) (k+1) < singularSum (lhs A B C) (k+1) := by
  have l := left_positive a b c e
  have r := right_positive a b c e
  rw [spectral_elt r,spectral_elt l]
  rw [trace_spectrum r.1,trace_spectrum l.1] at hn
  exact (spectral_support a b c e).strict l.eigenvalues_pos r.eigenvalues_pos hk hn

/-- The order is k+1. Retain the trace ratio as the first of the adjacent ratios. -/
theorem unital_sharpened (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : A+B+C = 1) {k : ℕ} (hk : k+1 ≤ Fintype.card ι) (h : 0 < k)
    {t : ℝ} (ht : t = tr (rhs A B C) / tr (lhs A B C)) :
    singularSum (rhs A B C) (k+1) / singularSum (lhs A B C) (k+1) ≤
      t * (1+(1-t)/k) ^ k := by
  have l := left_positive a b c e
  have r := right_positive a b c e
  rw [spectral_elt r,spectral_elt l]
  rw [trace_spectrum r.1,trace_spectrum l.1] at ht
  exact (spectral_support a b c e).bound l.eigenvalues_pos r.eigenvalues_pos hk h ht

end
end UnitalOrders
