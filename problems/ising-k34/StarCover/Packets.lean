import StarCover.Row

/-! Allowed packets in each regime. The stated price caps are convex at
fixed (d,h). The high test is a single rooted insertion with a suitable
common angle reduction v. The low test interpolates between the supplied
lower endpoint and the test at v = t. -/

namespace StarCover
noncomputable section
namespace Row
open Set
variable {t z : ℝ} {p q r : Port} (A : Row t z p q r) {d h e n c : ℝ}

/-- The two price rules never have to be mixed across regimes. -/
structure Ready (A : Row t z p q r) (d h e n c : ℝ) : Prop
    extends Packet z p q r d h e n c where
  high : d*A.ω ≤ h → c ≤ 2*A.b*e
  low : h < d*A.ω → c ≤ e + Real.sqrt 32

def Offers (d h e : ℝ) := ∃ n c, A.Ready d h e n c

theorem Offers.mix {A : Row t z p q r} {e' u : ℝ} (a : A.Offers d h e)
    (b : A.Offers d h e') (hu : 0 ≤ u) (hv : u ≤ 1) (ht : 0 ≤ d*h) :
    A.Offers d h (mix u e e') := by
  obtain ⟨n,c,P⟩ := a
  obtain ⟨n',c',P'⟩ := b
  refine ⟨StarCover.mix u n n', StarCover.mix u c c', P.toPacket.mix P'.toPacket hu hv ht, ?_, ?_⟩
  · intro hh
    have H := mix_mono hu hv (P.high hh) (P'.high hh)
    unfold StarCover.mix at *
    linarith only [H]
  · intro hh
    have H := mix_mono hu hv (P.low hh) (P'.low hh)
    unfold StarCover.mix at *
    linarith only [H]

theorem normalized {v : ℝ} (hv : v ∈ Ioc 0 t) :
    Test z p q r 1 (A.m v * width A.s v) (width A.s v) (A.m v) (price A.s v) := by
  have H := mul_pos hv.1 (sub_pos.mpr A.sl)
  have hc : (1/(v*(1-A.s))) * (v*(1-A.s)) = 1 := one_div_mul_cancel H.ne'
  have ht := (A.rays v hv).scale (one_div_pos.mpr H)
  rw [hc, mul_left_comm _ (A.m v), mul_left_comm _ (A.m v), hc, mul_one] at ht
  simpa only [one_div, inv_mul_eq_div, width, price] using ht

theorem high_ready {v : ℝ} (hd : 0 < d) (hv : v ∈ Ioc 0 t)
    (H : d * A.m v * (A.s+v^2) = h * (v*(1-A.s))) (hw : d*A.ω ≤ h) :
    A.Ready d h (h/A.m v) (d*A.m v) (d*price A.s v) := by
  have hm := A.mp ⟨hv.1.le, hv.2⟩
  have hh := (mul_pos hd A.ω_pos).trans_le hw
  have h1 : d * (A.m v * width A.s v) = h := by
    unfold width
    rw [← mul_assoc, ← mul_div_assoc, div_eq_iff (mul_pos hv.1 (sub_pos.mpr A.sl)).ne']
    exact H
  have h2 : d * width A.s v = h/A.m v :=
    (eq_div_iff hm.ne').mpr (by linarith only [h1])
  constructor
  · constructor
    · simpa only [h1,h2,mul_one] using (A.normalized hv).scale hd
    · exact div_pos hh hm
    · exact mul_pos hd hm
    · exact le_of_eq (by rw [mul_assoc, mul_div_cancel₀ _ hm.ne'])
  · intro _
    rw [← h2]
    linarith only [mul_le_mul_of_nonneg_left (A.high_price hv.1) hd.le]
  · intro ht
    exact (ht.not_le hw).elim

theorem low_ready {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hh : h = mix u (A.n₀*A.e₀) A.ω) (hg : 2 ≤ h) (hl : h < A.ω) :
    A.Ready 1 h (mix u A.e₀ A.τ) (mix u A.n₀ (A.m t)) (mix u A.c₀ (price A.s t)) := by
  have hn := mix_pos hu hv (A.mt.trans_le A.n₀_ge) A.mt
  have ht : h ≤ mix u A.n₀ (A.m t) * mix u A.e₀ A.τ := by
    rw [hh]
    exact reverse_trade hu hv A.n₀_ge A.e₀_le
  constructor
  · constructor
    · have hp := A.first.mix (A.normalized (show t ∈ Ioc 0 t from ⟨A.tp, le_rfl⟩)) hu hv
      rw [mix_self] at hp
      rw [hh]
      exact hp
    · exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < h) ht) hn.le
    · exact hn
    · simpa only [one_mul] using ht
  · intro hw
    rw [one_mul] at hw
    exact (hl.not_le hw).elim
  · intro _
    have H := mix_mono hu hv A.c₀_le A.price_le
    unfold mix at *
    linarith only [H]

end Row
end
end StarCover
