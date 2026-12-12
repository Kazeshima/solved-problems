import MirrorSchur.Sandwich
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-! The two matrix polynomials from Edit 3 of Malkoun's answer. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem scale_psd {M : Mat ι} (h : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  constructor
  · rw [IsHermitian, conjTranspose_smul, h.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  intro x
  rw [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (by simpa [Complex.nonneg_iff] using hc) (h.2 x)

def S (A B D : Mat ι) := A + B + D
def T (A B D : Mat ι) := A^2 + B^2 + D^2
def U (A B D : Mat ι) := A^3 + B^3 + D^3

def L (A B D : Mat ι) := (2 : ℂ) • (S A B D ^ 3 + (6 : ℂ) • U A B D)
def R (A B D : Mat ι) := (5 : ℂ) • (S A B D * T A B D + T A B D * S A B D)

variable {A B D : Mat ι}
theorem l_psd (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    (L A B D).PosSemidef := by
  have s := ((a.add b).add d).pow 3
  have u := ((a.pow 3).add (b.pow 3)).add (d.pow 3)
  simpa only [L, S, U, Complex.ofReal_ofNat] using
    scale_psd (s.add (scale_psd u (c := 6) (by norm_num))) (c := 2) (by norm_num)

theorem r_herm (a : A.IsHermitian) (b : B.IsHermitian) (d : D.IsHermitian) :
    (R A B D).IsHermitian := by
  have s : (S A B D).IsHermitian := (a.add b).add d
  have t : (T A B D).IsHermitian := ((a.pow 2).add (b.pow 2)).add (d.pow 2)
  rw [IsHermitian, R, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, s.eq, t.eq, add_comm]
  simp

private theorem factor (s : Mat ι) (a : A.PosSemidef) (hs : s.IsHermitian) (v : ℝ) :
    (s * A * s + (v : ℂ) • (s * A^2 + A^2 * s) + (v : ℂ)^2 • A^3).PosSemidef := by
  have h := a.conjTranspose_mul_mul_same (s + (v : ℂ) • A)
  rw [conjTranspose_add, conjTranspose_smul, hs.eq, a.isHermitian.eq,
    Complex.star_def, Complex.conj_ofReal] at h
  convert h using 1
  simp only [sq, pow_succ, pow_zero, mul_one, one_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, mul_assoc]
  abel

theorem form (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) (v : ℝ) :
    (S A B D ^ 3 + (v : ℂ) • (S A B D * T A B D + T A B D * S A B D)
      + (v : ℂ)^2 • U A B D).PosSemidef := by
  let s := S A B D
  have hs : s.IsHermitian := ((a.add b).add d).isHermitian
  have h := ((factor s a hs v).add (factor s b hs v)).add (factor s d hs v)
  have e3 : S A B D ^ 3 = s * (A+B+D) * s := by rw [pow_succ, sq]; rfl
  rw [e3]
  convert h using 1
  dsimp only [s, T, U]
  simp only [mul_add, add_mul, smul_add]
  abel

end
end MirrorSchur
