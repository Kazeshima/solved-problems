import Finch.Limits

namespace Finch

noncomputable section

open Filter Topology

theorem A_upper (n : ℕ) : A n ≤ n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨r,hl,hu⟩ : ∃ r : ℕ, 2^r ≤ n ∧ n < 2^(r+1) :=
      ⟨Nat.log 2 n,Nat.pow_log_le_self _ hn,Nat.lt_pow_succ_log_self (by decide) _⟩
    rw [pow_succ'] at hu
    obtain ⟨j,hj,rfl⟩ : ∃ j, j < 2^r ∧ n = 2^r+j := ⟨n-2^r,by omega,by omega⟩
    have he : 4^r = ((2:ℕ)^r)^2 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℕ)^2 = 4 by decide]
    rw [A_block hj.le,he]
    nlinarith only [ih j (by omega),Nat.mul_le_mul_right j hj.le]

theorem scaled_upper {n : ℕ} (hn : 0 < n) : scaled A n ≤ 1 := by
  unfold scaled
  rw [div_le_one (by positivity)]
  exact_mod_cast A_upper n

theorem dyadic_limit {f : ℕ → ℝ} {w : ℝ}
    (hf : Tendsto (fun n => f n-w*scaled A n) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ => f (2^i)) atTop (𝓝 w) := by
  simpa [scaled] using sample_limit hf (by decide : 0 < 1)

theorem scale_limsup {f : ℕ → ℝ} {w : ℝ} (hw : 0 < w)
    (hf : Tendsto (fun n => f n-w*scaled A n) atTop (𝓝 0)) :
    limsup f atTop = w := by
  have he : ∀ b : ℝ, w < b → ∀ᶠ n in atTop, f n ≤ b := by
    intro b hb
    filter_upwards [hf.eventually_le_const (sub_pos.mpr hb),eventually_ge_atTop 1] with n hh hn
    linarith [mul_le_mul_of_nonneg_left (scaled_upper hn) hw.le]
  have hl : ∀ᶠ n in atTop, -1 ≤ f n := by
    filter_upwards [hf.eventually_const_le (by norm_num : (-1:ℝ) < 0),
      eventually_ge_atTop 1] with n hh hn
    linarith [mul_nonneg hw.le (le_trans (by norm_num : (0:ℝ) ≤ 1/4) (scaled_bounds hn).1)]
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc,hb⟩ := exists_between h
    exact not_le_of_gt hb (limsup_le_of_le
      (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le (he c hc))
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le (he (w+1) (by linarith)))
    intro b hb
    have hh : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop := by
      refine tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun i hi => ?_⟩)
      exact hi.trans Nat.lt_two_pow_self.le
    exact le_of_tendsto (dyadic_limit hf) (hh.eventually hb)

theorem T_limsup : limsup (scaled T) atTop = 2/3 := scale_limsup (by norm_num) T_limit
theorem U_limsup : limsup (scaled U) atTop = 4/3 := scale_limsup (by norm_num) U_limit

end
end Finch
