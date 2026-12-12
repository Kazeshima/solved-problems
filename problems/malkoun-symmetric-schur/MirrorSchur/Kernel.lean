import MirrorSchur.StrictCompare

/-! Kernels of the positive cubic pencil. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B D : Mat ι} {v : ι → ℂ}

omit [DecidableEq ι] in
theorem split_zero (a : A.PosSemidef) (b : B.PosSemidef) (h : (A+B) *ᵥ v = 0) :
    A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  have hh := ((a.add b).dotProduct_mulVec_zero_iff v).mpr h
  rwa [add_mulVec, dotProduct_add, add_eq_zero_iff_of_nonneg (a.2 v) (b.2 v),
    a.dotProduct_mulVec_zero_iff, b.dotProduct_mulVec_zero_iff] at hh

omit [DecidableEq ι] in
theorem drop_first (a : A.PosSemidef) (h : (Bᴴ * A * B) *ᵥ v = 0) :
    A *ᵥ (B *ᵥ v) = 0 := by
  have hh := ((a.conjTranspose_mul_mul_same B).dotProduct_mulVec_zero_iff v).mpr h
  rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    a.dotProduct_mulVec_zero_iff] at hh

def aug (S₀ X : Mat ι) (r : ℝ) := S₀ + (r:ℂ) • X
def sqterm (S₀ X : Mat ι) (r : ℝ) := (aug S₀ X r)ᴴ * X * aug S₀ X r

theorem sum_form (a : A.IsHermitian) (b : B.IsHermitian) (d : D.IsHermitian)
    (r : ℝ) (s : Mat ι) (hs : s = S A B D) :
    sqterm s A r + sqterm s B r + sqterm s D r =
      s^3 + (r:ℂ) • (s * T A B D + T A B D * s) + (r:ℂ)^2 • U A B D := by
  have h : s.IsHermitian := hs ▸ (a.add b).add d
  have eq : s^3 = s * (A+B+D) * s := by rw [pow_succ, sq, hs]; rfl
  rw [eq]
  simp only [sqterm, aug, T, U, pow_succ _ 2, sq, conjTranspose_add, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, a.eq, b.eq, d.eq, h.eq, mul_add, add_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  abel

theorem aug_zero (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (s : Mat ι) (hs : s = S A B D)
    (h : (sqterm s A r + sqterm s B r + sqterm s D r) *ᵥ v = 0) :
    A *ᵥ v = 0 ∧ B *ᵥ v = 0 ∧ D *ᵥ v = 0 := by
  have u : (sqterm s A r).PosSemidef := a.conjTranspose_mul_mul_same _
  have w : (sqterm s B r).PosSemidef := b.conjTranspose_mul_mul_same _
  have x : (sqterm s D r).PosSemidef := d.conjTranspose_mul_mul_same _
  obtain ⟨huv,hx⟩ := split_zero (u.add w) x h
  obtain ⟨hu,hw⟩ := split_zero u w huv
  have ha := drop_first a (B := aug s A r) hu
  have hb := drop_first b (B := aug s B r) hw
  have hd := drop_first d (B := aug s D r) hx
  have hss : s.IsHermitian := hs ▸ (a.1.add b.1).add d.1
  have sg : (sᴴ * 1 * s + (r:ℂ) • T A B D) *ᵥ v = 0 := by
    rw [hss.eq, mul_one, hs, S, T]
    simp only [aug, hs, S, sq, ← mulVec_mulVec, add_mulVec, mulVec_add,
      smul_mulVec_assoc, mulVec_smul, smul_add] at ha hb hd ⊢
    convert congrArg₂ (· + ·) (congrArg₂ (· + ·) ha hb) hd using 1
    · ac_rfl
    · simp
  have g : (T A B D).PosSemidef := ((a.pow 2).add (b.pow 2)).add (d.pow 2)
  have f := (split_zero (posSemidef_conjTranspose_mul_self s) (scale_psd g hr)
    (by simpa only [mul_one] using sg : (sᴴ * s + (r:ℂ) • T A B D) *ᵥ v = 0)).1
  have h0 := drop_first (B := s) PosSemidef.one (by simpa using f : (sᴴ * 1 * s) *ᵥ v = 0)
  rw [one_mulVec, hs] at h0
  obtain ⟨hab,hc⟩ := split_zero (a.add b) d h0
  exact ⟨(split_zero a b hab).1,(split_zero a b hab).2,hc⟩

end
end MirrorSchur
