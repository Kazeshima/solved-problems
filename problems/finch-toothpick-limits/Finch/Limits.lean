import Finch.Gap

namespace Finch

noncomputable section

open Filter Topology

theorem reciprocal_limit :
    Tendsto (fun n : ℕ => 1 / (n:ℝ)^2) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

theorem T_limit :
    Tendsto (fun n => scaled T n - (2/3)*scaled A n) atTop (𝓝 0) := by
  have hh := (gap_limit.const_mul (2/3:ℝ)).add (reciprocal_limit.const_mul (1/3:ℝ))
  rw [mul_zero,mul_zero,add_zero] at hh
  apply hh.congr'
  refine eventually_atTop.2 ⟨1,fun n h => ?_⟩
  have he : 3*(T n:ℝ) = 2*B n + 1 := by exact_mod_cast toothpick_profile h
  have ht : (T n:ℝ) = (2*B n+1)/3 := by linarith
  simp only [scaled,ht]
  ring

theorem U_limit :
    Tendsto (fun n => scaled U n - (4/3)*scaled A n) atTop (𝓝 0) := by
  have hh := reciprocal_limit.const_mul (-1/3:ℝ)
  rw [mul_zero] at hh
  apply hh.congr'
  refine eventually_atTop.2 ⟨1,fun n h => ?_⟩
  have he : 4*(A n:ℝ) = 3*U n + 1 := by exact_mod_cast profile h
  have ht : (U n:ℝ) = (4*A n-1)/3 := by linarith
  simp only [scaled,ht]
  ring

theorem difference_limit :
    Tendsto (fun n => scaled U n - 2*scaled T n) atTop (𝓝 0) := by
  have hh := U_limit.sub (T_limit.const_mul 2)
  rw [mul_zero,sub_zero] at hh
  exact hh.congr' (Eventually.of_forall fun _ => by ring)

theorem sample_limit {f : ℕ → ℝ} {w : ℝ}
    (hf : Tendsto (fun n => f n - w*scaled A n) atTop (𝓝 0)) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun i : ℕ => f (2^i*m)) atTop (𝓝 (w*scaled A m)) := by
  have hh : Tendsto (fun i : ℕ => 2^i*m) atTop atTop := by
    refine tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun i hi => ?_⟩)
    exact hi.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))
  have hi := (hf.comp hh).add_const (w*scaled A m)
  rw [zero_add] at hi
  exact hi.congr' (Eventually.of_forall fun i => by simp [self_similar])

theorem scale_liminf {f : ℕ → ℝ} {w : ℝ} (hw : 0 < w)
    (hf : Tendsto (fun n => f n - w*scaled A n) atTop (𝓝 0)) :
    liminf f atTop = w*digitalMin := by
  have hl : ∀ᶠ n in atTop, -1 ≤ f n := by
    filter_upwards [hf.eventually_const_le (by norm_num : (-1:ℝ) < 0),
      eventually_ge_atTop 1] with n he hn
    linarith [mul_nonneg hw.le (le_trans (by norm_num : (0:ℝ) ≤ 1/4) (scaled_bounds hn).1)]
  have hu : ∀ᶠ n in atTop, f n ≤ 1+4*w := by
    filter_upwards [hf.eventually_le_const (by norm_num : (0:ℝ) < 1),
      eventually_ge_atTop 1] with n he hn
    linarith [mul_le_mul_of_nonneg_left (scaled_bounds hn).2 hw.le]
  apply le_antisymm
  · apply liminf_le_of_le (isBoundedUnder_of_eventually_ge hl)
    intro b hb
    rw [mul_comm,←div_le_iff₀ hw]
    apply le_digitalMin
    intro m hm
    rw [div_le_iff₀ hw,mul_comm]
    have hh : Tendsto (fun i : ℕ => 2^i*m) atTop atTop := by
      refine tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun i hi => ?_⟩)
      exact hi.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))
    exact ge_of_tendsto (sample_limit hf hm) (hh.eventually hb)
  · apply le_of_forall_lt
    intro b hb
    obtain ⟨c,hc,hb⟩ := exists_between hb
    apply hc.trans_le
    apply le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    filter_upwards [hf.eventually_const_le (sub_neg.2 hb),
      eventually_ge_atTop 1] with n he hn
    linarith [mul_le_mul_of_nonneg_left (digitalMin_le hn) hw.le]

theorem T_liminf : liminf (scaled T) atTop = (2/3)*digitalMin :=
  scale_liminf (by norm_num) T_limit

theorem U_liminf : liminf (scaled U) atTop = (4/3)*digitalMin :=
  scale_liminf (by norm_num) U_limit

/-- Finch's question, with both sequences indexed from the singleton stage 1. -/
theorem finch : liminf (scaled U) atTop = 2*liminf (scaled T) atTop := by
  rw [U_liminf,T_liminf]
  ring

end
end Finch
