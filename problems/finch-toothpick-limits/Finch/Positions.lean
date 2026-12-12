import Finch.Minimizers

namespace Finch

noncomputable section

open Filter Topology

def Localized (g : ℕ → ℕ) :=
  ∀ᶠ r in atTop, (g r:ℝ)/2^r ∈ Set.Icc ((z100:ℝ)/10^100) (((z100:ℝ)+1)/10^100)

theorem Minimizes.localized {f : ℕ → ℝ} {w : ℝ} {g : ℕ → ℕ}
    (hg : Minimizes f g) (hw : 0 < w)
    (hf : Tendsto (fun n => f n-w*scaled A n) atTop (𝓝 0)) : Localized g := by
  have hh := ((hg.converges hw hf).sub (hf.comp hg.grows)).div_const w
  rw [sub_zero,mul_div_cancel_left₀ _ hw.ne'] at hh
  have hi : Tendsto (fun r => scaled A (g r)) atTop (𝓝 digitalMin) := by
    refine hh.congr' (Eventually.of_forall (fun i => ?_))
    change (f (g i) - (f (g i) - w*scaled A (g i)))/w = _
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hw.ne']
  unfold Localized
  filter_upwards [eventually_ge_atTop 336,hi.eventually_lt_const witness_above] with r hr hu
  exact location hr (hg r).1 hu

/-- All tie choices for the minimizing stages in OEIS A170927. -/
theorem toothpick_positions {g : ℕ → ℕ} (hg : Minimizes (scaled T) g) :
    Tendsto (fun r => scaled T (g r)) atTop (𝓝 ((2/3)*digitalMin)) ∧ Localized g :=
  ⟨hg.converges (by norm_num) T_limit,hg.localized (by norm_num) T_limit⟩

/-- All tie choices for the minimizing stages in OEIS A260239. -/
theorem ulam_positions {g : ℕ → ℕ} (hg : Minimizes (scaled U) g) :
    Tendsto (fun r => scaled U (g r)) atTop (𝓝 ((4/3)*digitalMin)) ∧ Localized g :=
  ⟨hg.converges (by norm_num) U_limit,hg.localized (by norm_num) U_limit⟩

end
end Finch
