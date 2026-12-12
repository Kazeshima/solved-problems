import StarCover.Moments

/-! Convexity at fixed pair coefficients, and interpolation of two tests
when the incoming and cubic coefficients are oppositely ordered. -/

namespace StarCover
noncomputable section

variable {u a b c e n e' n' : ℝ}

theorem mix_mono (hu : 0 ≤ u) (hv : u ≤ 1) {a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    mix u a b ≤ mix u a' b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left hb hu)

theorem mix_pos (hu : 0 ≤ u) (hv : u ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix u a b := by
  apply lt_of_lt_of_le (lt_min ha hb)
  simpa only [mix_self] using mix_mono hu hv (min_le_left a b) (min_le_right a b)

theorem reverse_trade (hu : 0 ≤ u) (hv : u ≤ 1) (hn : n' ≤ n) (he : e ≤ e') :
    mix u (n*e) (n'*e') ≤ mix u n n' * mix u e e' := by
  have hh := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv))
    (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr he))
  unfold mix
  linarith only [hh]

theorem fixed_trade (hu : 0 ≤ u) (hv : u ≤ 1) (ht : 0 ≤ a)
    (he : 0 < e) (hf : 0 < e') (hne : a ≤ n*e) (hnf : a ≤ n'*e') :
    a ≤ mix u n n' * mix u e e' := by
  have cross : 2*a ≤ n*e' + n'*e := by
    apply le_of_mul_le_mul_right _ (mul_pos he hf)
    linarith only [mul_le_mul_of_nonneg_right hne (sq_nonneg e'),
      mul_le_mul_of_nonneg_right hnf (sq_nonneg e), mul_nonneg ht (sq_nonneg (e-e'))]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left cross (mul_nonneg hu (sub_nonneg.mpr hv)),
    mul_le_mul_of_nonneg_left hne (sq_nonneg (1-u)), mul_le_mul_of_nonneg_left hnf (sq_nonneg u)]

theorem Packet.mix {z : ℝ} {p q r : Port} {d h c' : ℝ}
    (A : Packet z p q r d h e n c) (B : Packet z p q r d h e' n' c')
    (hu : 0 ≤ u) (hv : u ≤ 1) (ht : 0 ≤ d*h) :
    Packet z p q r d h (StarCover.mix u e e') (StarCover.mix u n n') (StarCover.mix u c c') where
  test := by simpa only [mix_self] using A.test.mix B.test hu hv
  positive := mix_pos hu hv A.positive B.positive
  incoming := mix_pos hu hv A.incoming B.incoming
  trade := fixed_trade hu hv ht A.positive B.positive A.trade B.trade

end
end StarCover
