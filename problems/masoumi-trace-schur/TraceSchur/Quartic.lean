import TraceSchur.Basic

/-! # The trace Schur inequality at exponent two

The identity here needs only Hermiticity. No square roots appear. -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
noncomputable section
variable {ι : Type*} [Fintype ι]

private def q (A B C D : Mat ι) := tr (A * B * C * D)

private theorem rot (A B C D : Mat ι) : q A B C D = q B C D A := by
  unfold q
  rw [mul_assoc A B, mul_assoc A, tr_rot A]

private def term (A B C : Mat ι) := q A A A A - q A A A B - q A A A C + q A A B C

private theorem expand_term (A B C : Mat ι) :
    tr (A * A * (A - B) * (A - C)) = term A B C := by
  simp only [term, mul_sub, sub_mul, tr_sub]
  rw [rot A A A B]
  unfold q
  ring

private def diff (A B C : Mat ι) := A * (A - C) - B * (B - C)

private theorem norm_sub (X Y : Mat ι) :
    tr ((X - Y)ᴴ * (X - Y)) = tr (Xᴴ * X) + tr (Yᴴ * Y) - 2 * tr (Xᴴ * Y) := by
  have h := tr_star (Xᴴ * Y)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  simp only [conjTranspose_sub, mul_sub, sub_mul, tr_sub]
  linarith

private theorem diag {A C : Mat ι} (a : A.IsHermitian) (c : C.IsHermitian) :
    tr ((A * (A - C))ᴴ * (A * (A - C))) =
      q A A A A - 2 * q A A A C + q A A C C := by
  rw [conjTranspose_mul, (a.sub c).eq, a.eq]
  simp only [mul_sub, sub_mul, tr_sub, ← mul_assoc]
  change q A A A A - q C A A A - (q A A A C - q C A A C) = _
  rw [rot C A A A, rot C A A C]
  ring

private theorem cross {A B C : Mat ι} (a : A.IsHermitian) (c : C.IsHermitian) :
    tr ((A * (A - C))ᴴ * (B * (B - C))) =
      q A A B B - q A A B C - q B B C A + q C C A B := by
  rw [conjTranspose_mul, (a.sub c).eq, a.eq]
  simp only [mul_sub, sub_mul, tr_sub, ← mul_assoc]
  change q A A B B - q C A B B - (q A A B C - q C A B C) = _
  rw [rot C A B B, rot A B B C, ← rot C C A B]
  ring

private theorem expand_square {A B C : Mat ι} (a : A.IsHermitian)
    (b : B.IsHermitian) (c : C.IsHermitian) :
    tr ((diff A B C)ᴴ * diff A B C) =
      q A A A A - 2 * q A A A C + q A A C C +
      (q B B B B - 2 * q B B B C + q B B C C) -
      2 * (q A A B B - q A A B C - q B B C A + q C C A B) := by
  unfold diff
  rw [norm_sub, diag a c, diag b c, cross a c]

/-- The noncommutative sum-of-squares identity, without a positivity hypothesis. -/
theorem quartic_identity [DecidableEq ι] {A B C : Mat ι} (a : A.IsHermitian)
    (b : B.IsHermitian) (c : C.IsHermitian) :
    2 * tr (schur 2 A B C) =
      tr ((diff A B C)ᴴ * diff A B C) + tr ((diff B C A)ᴴ * diff B C A) +
      tr ((diff C A B)ᴴ * diff C A B) := by
  simp only [schur, pow_two, tr_add, expand_term, term]
  rw [expand_square a b c, expand_square b c a, expand_square c a b,
    rot A A C C, rot A C C A, rot B B A A, rot B A A B, rot C C B B, rot C B B C]
  ring

theorem schur_two [DecidableEq ι] {A B C : Mat ι} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hc : C.IsHermitian) : 0 ≤ tr (schur 2 A B C) := by
  linarith only [quartic_identity ha hb hc, tr_square (diff A B C),
    tr_square (diff B C A), tr_square (diff C A B)]

end
end TraceSchur
