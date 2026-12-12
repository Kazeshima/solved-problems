import MirrorSchur.StrictOrder
import MirrorSchur.Trace

/-! Strictness under kernel containment and a nonzero trace. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def kernels (P Q : Mat ι) := ∀ v, P *ᵥ v = 0 → Q *ᵥ v = 0

theorem kernels.rotate {P Q : Mat ι} (h : kernels P Q) (V : unitaryGroup ι ℂ) :
    kernels (MirrorSchur.rotate V P) (MirrorSchur.rotate V Q) := by
  intro v hv
  have hp := congrArg (fun x => (V : Mat ι) *ᵥ x) hv
  dsimp only [MirrorSchur.rotate] at hp ⊢
  simp only [← mulVec_mulVec] at hp ⊢
  have hV : (V : Mat ι) * star (V : Mat ι) = 1 := V.2.2
  rw [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at hp
  rw [h _ hp, mulVec_zero]

theorem strict_compare {P Q : Mat ι} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hz : kernels P Q) (hq' : 0 < e Q 1) {k : ℕ} (hk : 0 < k) (he : 0 < e (P+Q) k) :
    |e (P-Q) k| < e (P+Q) k := by
  let V := hp.isHermitian.eigenvectorUnitary
  let d := hp.isHermitian.eigenvalues
  have a : rotate V P = diagonal (fun i => (d i : ℂ)) :=
    hp.isHermitian.star_mul_self_mul_eq_diagonal
  have b : rotate V (P - Q) = rotate V P - rotate V Q := by
    simp only [rotate, mul_sub, sub_mul]
  have c : rotate V (P + Q) = rotate V P + rotate V Q := by
    simp only [rotate, mul_add, add_mul]
  have z := hz.rotate V
  rw [a] at z
  have zz (i) (hi : d i = 0) (j) : rotate V Q j i = 0 := by
    have hu : diagonal (fun i => (d i : ℂ)) *ᵥ Pi.single i 1 = 0 := by
      rw [mulVec_single_one]
      ext l
      rw [transpose_apply, diagonal_apply]
      split
      · rename_i hli
        rw [hli, hi, Complex.ofReal_zero]
        rfl
      rfl
    have h := z _ hu
    rw [mulVec_single_one] at h
    exact congrFun h j
  rw [← e_rotate V, e_trace, TraceSchur.tr, Matrix.trace, Complex.re_sum] at hq'
  obtain ⟨j,hj⟩ : ∃ j, 0 < (rotate V Q j j).re := by
    by_contra! h
    exact (not_le_of_gt hq') (sum_nonpos fun i _ => h i)
  rw [← e_rotate V, c, a] at he
  rw [← e_rotate V (P - Q), ← e_rotate V (P + Q), b, c, a]
  exact strict_diag hp.eigenvalues_nonneg (psd_rotate hq V) zz j hj hk he

end
end MirrorSchur
