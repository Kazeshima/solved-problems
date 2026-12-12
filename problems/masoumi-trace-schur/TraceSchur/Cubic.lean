import TraceSchur.Basic

/-! # The trace Schur inequality at exponent one

We use a symmetric trilinear form, with no division by two. Orthogonality of
the positive and negative parts makes the expansion in `local_balance` work.
The last two terms of that identity sum to zero after centering.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Twice the symmetrised real trace of three factors. -/
private def T (A B C : Mat ι) := tr (A * B * C) + tr (A * C * B)

private theorem sym12 (A B C : Mat ι) : T A B C = T B A C := by
  unfold T
  rw [mul_assoc A B C, tr_rot A (B * C), mul_assoc A C B, tr_rot A (C * B),
      mul_assoc C B A, tr_rot C (B * A), mul_assoc B A C]
  simp only [mul_assoc]
  ring

private theorem sym23 (A B C : Mat ι) : T A B C = T A C B := by
  unfold T
  ring

private theorem sub1 (A B C D : Mat ι) : T (A - B) C D = T A C D - T B C D := by
  simp only [T, sub_mul, tr_sub]
  ring
private theorem sub2 (A B C D : Mat ι) : T A (B - C) D = T A B D - T A C D := by
  simp only [T, mul_sub, sub_mul, tr_sub]
  ring
private theorem sub3 (A B C D : Mat ι) : T A B (C - D) = T A B C - T A B D := by
  simp only [T, mul_sub, sub_mul, tr_sub]
  ring
private theorem add1 (A B C D : Mat ι) : T (A + B) C D = T A C D + T B C D := by
  simp only [T, add_mul, tr_add]
  ring
private theorem add2 (A B C D : Mat ι) : T A (B + C) D = T A B D + T A C D := by
  simp only [T, mul_add, add_mul, tr_add]
  ring
private theorem add3 (A B C D : Mat ι) : T A B (C + D) = T A B C + T A B D := by
  simp only [T, mul_add, add_mul, tr_add]
  ring

private theorem scale1 (r : ℕ) (A B C : Mat ι) :
    T (r • A) B C = r * T A B C := by
  simp only [T, tr, smul_mul_assoc, trace_smul, Complex.re_nsmul]
  simp only [nsmul_eq_mul]
  ring
private theorem scale2 (r : ℕ) (A B C : Mat ι) :
    T A (r • B) C = r * T A B C := by
  rw [sym12, scale1, sym12 B]
private theorem scale3 (r : ℕ) (A B C : Mat ι) :
    T A B (r • C) = r * T A B C := by
  rw [sym23, scale2, sym23 A C]

private theorem mixed {P N : Mat ι} (hp : P.IsHermitian) (hn : N.IsHermitian)
    (h : P * N = 0) (X : Mat ι) : T X P N = 0 := by
  have hn' : N * P = 0 := by
    simpa [conjTranspose_mul, hp.eq, hn.eq] using congrArg Matrix.conjTranspose h
  simp [T, mul_assoc, h, hn', tr]

private theorem T_nonneg [DecidableEq ι] {A B : Mat ι} (ha : A.PosSemidef)
    (hb : B.IsHermitian) : 0 ≤ T A B B := by
  have h := tr_weighted ha B
  rw [hb.eq, ← mul_assoc] at h
  exact add_nonneg h h

private theorem hermT {A B C : Mat ι} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hc : C.IsHermitian) :
    T A B C = 2 * tr (A * B * C) := by
  have e := tr_star (A * B * C)
  rw [conjTranspose_mul, conjTranspose_mul, ha.eq, hb.eq, hc.eq, ← mul_assoc,
    tr_rot (C * B) A, ← mul_assoc] at e
  unfold T
  linarith

/- The following expansions only use trilinearity and permutation symmetry. -/
local macro "expand_T" : tactic =>
  `(tactic| (simp only [sub1, sub2, sub3, add1, add2, add3, scale1, scale2, scale3,
    sym12, sym23, Nat.cast_ofNat]; ring))

private def centered (S X : Mat ι) := T S X X + 2 * T X X X

private theorem center [DecidableEq ι] {A B C : Mat ι}
    (a : A.IsHermitian) (b : B.IsHermitian) (c : C.IsHermitian) :
    let S := A + B + C
    36 * tr (schur 1 A B C) = centered S (3 • A - S) +
      centered S (3 • B - S) + centered S (3 • C - S) := by
  simp only [schur, pow_one, tr_add, centered]
  have h1 := hermT a (a.sub b) (a.sub c)
  have h2 := hermT b (b.sub c) (b.sub a)
  have h3 := hermT c (c.sub a) (c.sub b)
  rw [show (36 : ℝ) = 18 * 2 by norm_num, mul_assoc, mul_add (2 : ℝ), mul_add (2 : ℝ),
    ← h1, ← h2, ← h3]
  expand_T

private def remainder (L P N : Mat ι) :=
  16 * (T P P P - T N N N + T L P P) + 4 * T L N N

private def correction (S L P N : Mat ι) :=
  16 * T S L P - 4 * T S L N - 4 * T (S + (P - N)) L L

private theorem local_balance {P N : Mat ι} (S L : Mat ι)
    (hp : P.PosSemidef) (hn : N.PosSemidef) (ho : P * N = 0) :
    let A := S + (P - N)
    let M := 4 • P - 2 • L - N
    16 * centered S (P - N) =
      T A M M + 15 * T A N N + remainder L P N + correction S L P N := by
  have h := mixed hp.1 hn.1 ho
  have h1 := h S
  have h2 := h L
  have h3 := h P
  have h4 := h N
  simp only [centered, remainder, correction, sub1, sub2, sub3, add1, add2, add3,
    scale1, scale2, scale3, sym12, sym23, Nat.cast_ofNat] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

private theorem local_bound [DecidableEq ι] {P N S : Mat ι} (L : Mat ι)
    (hp : P.PosSemidef) (hn : N.PosSemidef) (ho : P * N = 0)
    (hl : L.IsHermitian) (ha : (S + (P - N)).PosSemidef) :
    remainder L P N + correction S L P N ≤ 16 * centered S (P - N) := by
  rw [local_balance S L hp hn ho]
  have hm : (4 • P - 2 • L - N).IsHermitian := by
    show (4 • P - 2 • L - N)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, hp.1.eq, hn.1.eq, hl.eq]
  linarith only [T_nonneg ha hm, T_nonneg ha hn.1]

private def rest (L P N : Mat ι) :=
  32 * T L P P - 4 * T P L L - 12 * T N L L

private theorem remainder_bound [DecidableEq ι] {L P N : Mat ι}
    (hp : P.PosSemidef) (hn : N.PosSemidef) (hl : L.IsHermitian)
    (hr : (L - N).PosSemidef) : rest L P N ≤ remainder L P N := by
  have h : (2 • P - L).IsHermitian := by
    show (2 • P - L)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, hp.1.eq]
    rw [hl.eq]
  have a := T_nonneg hp h
  have b := T_nonneg hn (hl.sub hn.1)
  have c := T_nonneg hr hn.1
  simp only [rest, remainder, sub1, sub2, sub3, scale1, scale2, scale3,
    sym12, sym23, Nat.cast_ofNat] at a b c ⊢
  linarith only [a,b,c]

private theorem frame [DecidableEq ι] {P Q R N : Mat ι} (hp : P.PosSemidef)
    (hq : Q.PosSemidef) (hr : R.PosSemidef) (hn : N.PosSemidef) (ho : P * N = 0) :
    T N (P + Q + R) (P + Q + R) ≤
      2 * (T N P P + T N Q Q + T N R R) := by
  have a := T_nonneg hn (hq.1.sub hr.1)
  have b := mixed hp.1 hn.1 ho P
  have c := mixed hp.1 hn.1 ho Q
  have d := mixed hp.1 hn.1 ho R
  simp only [sub1, sub2, sub3, add1, add2, add3, sym12, sym23] at a b c d ⊢
  linarith only [a,b,c,d]

private theorem total_rest [DecidableEq ι] {L P Q R N O W : Mat ι}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hr : R.PosSemidef)
    (hn : N.PosSemidef) (ho : O.PosSemidef) (hw : W.PosSemidef)
    (hpn : P * N = 0) (hqo : Q * O = 0) (hrw : R * W = 0)
    (h1 : P + Q + R = L) (h2 : N + O + W = L) :
    0 ≤ rest L P N + rest L Q O + rest L R W := by
  have a := frame hp hq hr hn hpn
  have b := frame hq hr hp ho hqo
  have c := frame hr hp hq hw hrw
  rw [h1] at a
  rw [show Q + R + P = L by rw [← h1]; abel] at b
  rw [show R + P + Q = L by rw [← h1]; abel] at c
  have h : T L L L ≤ 2 * (T L P P + T L Q Q + T L R R) := by
    have z (X : Mat ι) : T L X X = T N X X + T O X X + T W X X := by
      rw [← add1, ← add1, h2]
    rw [z L, z P, z Q, z R]
    linarith only [a,b,c]
  have j := congrArg (fun X => T X L L) h1
  have k := congrArg (fun X => T X L L) h2
  simp only [add1] at j k
  unfold rest
  linarith only [h,j,k]

private theorem cancel (S : Mat ι) {L P Q R N O W : Mat ι}
    (h1 : P + Q + R = L) (h2 : N + O + W = L) :
    correction S L P N + correction S L Q O + correction S L R W = 0 := by
  have hp := congrArg (fun X => T S L X) h1
  have hn := congrArg (fun X => T S L X) h2
  have jp := congrArg (fun X => T X L L) h1
  have jn := congrArg (fun X => T X L L) h2
  simp only [correction, add1, sub1, add3] at hp hn jp jn ⊢
  linarith only [hp,hn,jp,jn]

private theorem triple_psd [DecidableEq ι] {A : Mat ι} (ha : A.PosSemidef) :
    (3 • A).PosSemidef := by
  simpa only [two_smul, show (3 : ℕ) = 2 + 1 by rfl, add_smul, one_smul]
    using (show (A + A + A).PosSemidef from (ha.add ha).add ha)

/-- The first exponent holds even for singular matrices. -/
theorem schur_one [DecidableEq ι] {A B C : Mat ι} (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hc : C.PosSemidef) : 0 ≤ tr (schur 1 A B C) := by
  let S := A + B + C
  have hs : S.IsHermitian := (ha.1.add hb.1).add hc.1
  obtain ⟨P,N,hp,hn,hpn,ea⟩ := split ((triple_psd ha).1.sub hs)
  obtain ⟨Q,O,hq,ho,hqo,eb⟩ := split ((triple_psd hb).1.sub hs)
  obtain ⟨R,W,hr,hw,hrw,ec⟩ := split ((triple_psd hc).1.sub hs)
  let L := P + Q + R
  have h2 : N + O + W = L := by
    have z : P - N + (Q - O) + (R - W) = 0 := by
      rw [← ea, ← eb, ← ec]
      unfold S
      abel
    unfold L
    exact Eq.symm (sub_eq_zero.mp (show P + Q + R - (N + O + W) = 0 by
      rw [← z]; abel))
  have hl : L.IsHermitian := (hp.1.add hq.1).add hr.1
  have ra : (L - N).PosSemidef := by rw [← h2, show N + O + W - N = O + W by abel]; exact ho.add hw
  have rb : (L - O).PosSemidef := by rw [← h2, show N + O + W - O = N + W by abel]; exact hn.add hw
  have rc : (L - W).PosSemidef := by rw [← h2, add_sub_cancel_right]; exact hn.add ho
  have la := local_bound (S := S) L hp hn hpn hl (by
    rw [← ea, add_sub_cancel]; exact triple_psd ha)
  have lb := local_bound (S := S) L hq ho hqo hl (by
    rw [← eb, add_sub_cancel]; exact triple_psd hb)
  have lc := local_bound (S := S) L hr hw hrw hl (by
    rw [← ec, add_sub_cancel]; exact triple_psd hc)
  have eq := center ha.1 hb.1 hc.1
  dsimp only at eq
  rw [ea, eb, ec] at eq
  have t := total_rest hp hq hr hn ho hw hpn hqo hrw (L := L) rfl h2
  have u := cancel S (P := P) (Q := Q) (R := R) rfl h2
  linarith only [eq,t,u,la,lb,lc,remainder_bound hp hn hl ra,
    remainder_bound hq ho hl rb,remainder_bound hr hw hl rc]

end
end TraceSchur
