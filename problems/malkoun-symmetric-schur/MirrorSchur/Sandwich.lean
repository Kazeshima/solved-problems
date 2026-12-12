import MirrorSchur.Domination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two-sided determinant bound controls every elementary symmetric polynomial of the absolute spectrum. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem det_sandwich {D H : Mat ι} (hp : (D + H).PosSemidef) (hm : (D - H).PosSemidef) :
    ‖H.det‖ ≤ D.det.re := by
  have h := det_abs_sub hp hm
  rw [show D + H - (D - H) = (2 : ℂ) • H by rw [two_smul]; abel,
      show D + H + (D - H) = (2 : ℂ) • D by rw [two_smul]; abel, det_smul, det_smul,
      ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, norm_mul,
      Complex.norm_of_nonneg (by positivity), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem e_abs {H : Mat ι} (hh : H.IsHermitian) (k : ℕ) :
    |e H k| ≤ esymm (fun i => |hh.eigenvalues i|) k := by
  rw [spectrum hh, esymm, esymm]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [Finset.abs_prod, le_refl]

private theorem minor_norm {H : Mat ι} (hh : H.IsHermitian) (s : Finset ι) :
    ‖(minor (rotate hh.eigenvectorUnitary H) s).det‖ = ∏ i ∈ s, |hh.eigenvalues i| := by
  rw [rotate, hh.star_mul_self_mul_eq_diagonal, minor,
    submatrix_diagonal _ _ Subtype.val_injective, det_diagonal, norm_prod]
  rw [prod_subtype (p := fun i => i ∈ s) (F := Finset.Subtype.fintype s)
    s (fun _ => Iff.rfl) (fun i => |hh.eigenvalues i|)]
  exact prod_congr rfl fun i _ => (Complex.norm_real _).trans (Real.norm_eq_abs _)

theorem sandwich {D H : Mat ι} (hh : H.IsHermitian)
    (hp : (D + H).PosSemidef) (hm : (D - H).PosSemidef) (k : ℕ) :
    esymm (fun i => |hh.eigenvalues i|) k ≤ e D k := by
  let V := hh.eigenvectorUnitary
  rw [← e_rotate V D k, e_eq, esymm]
  refine sum_le_sum fun s _ => ?_
  rw [← minor_norm hh]
  apply det_sandwich
  · have u := psd_minor (psd_rotate hp V) s
    simp only [rotate, mul_add, add_mul] at u
    exact u
  · have u := psd_minor (psd_rotate hm V) s
    simp only [rotate, mul_sub, sub_mul] at u
    exact u

end
end MirrorSchur
