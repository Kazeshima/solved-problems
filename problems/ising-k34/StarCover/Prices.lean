import StarCover.Endpoint

/-!
The aggregate bound. Pair coefficients cancel exactly, while the
positive incoming terms pay for any deficit in the individual prices.
-/

namespace StarCover
noncomputable section

def Paid (b e n' e' n'' e'' c : ℝ) : Prop :=
  c ≤ b*(e+e'+e'') + n' + n''

variable {t z : ℝ} {p q r : Port} {A : Row t z p q r} {B : Row t z q r p} {C : Row t z r p q}
variable {d f g h j k e n c e' n' c' e'' n'' c'' : ℝ}

theorem Packet.pay {b x : ℝ} (P : Packet z p q r d h e n c)
    (hb : 0 ≤ b) (hx : x ≤ d*h) (hx' : 0 ≤ x) :
    2*Real.sqrt (b*x) ≤ n+b*e := by
  apply le_of_sq_le_sq _ (add_pos_of_pos_of_nonneg P.incoming
    (mul_nonneg hb P.positive.le)).le
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hb hx')]
  linarith only [sq_nonneg (n-b*e), mul_le_mul_of_nonneg_left (hx.trans P.trade) hb]

theorem Packet.pay_low {b : ℝ} (P : Packet z p q r d h e n c)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    Real.sqrt 32 ≤ 2*(n+b*e) := by
  have hb' : 0 ≤ b := by linarith
  have h2 : (2:ℝ) ≤ d*h := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (h2.trans P.trade) hb'
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg (by norm_num) (add_nonneg P.incoming.le (mul_nonneg hb' P.positive.le)),
    by linarith only [sq_nonneg (n-b*e),ht,hb]⟩

theorem Row.Ready.paid (X : A.Ready d h e n c)
    (Y : B.Ready f j e' n' c') (Z : C.Ready g k e'' n'' c'')
    (hf : 1 ≤ f) (hg : 1 ≤ g) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (cap : d*A.ω ≤ h → e ≤ e'+e'') : Paid A.b e n' e' n'' e'' c := by
  unfold Paid
  rcases le_or_gt (d*A.ω) h with ha|ha
  · linarith only [X.high ha, mul_le_mul_of_nonneg_left (cap ha) A.b_pos.le,
      Y.incoming,Z.incoming]
  · have hb := mul_le_mul_of_nonneg_right A.b_ge X.positive.le
    linarith only [X.low ha,Y.toPacket.pay_low A.b_ge hf hj,
      Z.toPacket.pay_low A.b_ge hg hk,hb]

theorem far_paid (A : Row t z p q r)
    (Y : B.Ready 1 (1+A.far) e' n' c') (Z : C.Ready 1 (A.far+1) e'' n'' c'')
    (hc : c ≤ A.b*e + 4*Real.sqrt (A.b*(1+A.far))) :
    Paid A.b e n' e' n'' e'' c := by
  have hp := A.far_pos
  have hh : 0 ≤ 1+A.far := by linarith
  have hh' := Y.toPacket.pay A.b_pos.le (x := 1+A.far) (by linarith) hh
  have hh'' := Z.toPacket.pay A.b_pos.le (x := 1+A.far) (by linarith) hh
  unfold Paid
  linarith only [hc,hh',hh'']

def Verdict (A : Row t z p q r) (B : Row t z q r p) (C : Row t z r p q) :=
  z ≤ A.b*p.single + B.b*q.single + C.b*r.single

theorem conclude (X : A.Ready d (f+g) e n c)
    (Y : B.Ready f (g+d) e' n' c') (Z : C.Ready g (d+f) e'' n'' c'')
    (hp : Paid A.b e n' e' n'' e'' c) (hq : Paid B.b e' n'' e'' n e c')
    (hr : Paid C.b e'' n e n' e' c'') : Verdict A B C := by
  unfold Verdict
  have ht := add_pos (add_pos X.positive Y.positive) Z.positive
  have h1 := X.test
  have h2 := Y.test
  have h3 := Z.test
  unfold Test at h1 h2 h3
  unfold Paid at hp hq hr
  apply le_of_mul_le_mul_left _ ht
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hp p.nn,
    mul_le_mul_of_nonneg_right hq q.nn,mul_le_mul_of_nonneg_right hr r.nn]

end
end StarCover
