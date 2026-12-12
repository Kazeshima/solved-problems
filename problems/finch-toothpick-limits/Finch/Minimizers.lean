import Finch.Location

namespace Finch

noncomputable section

open Filter Topology

def Minimizes (f : ℕ → ℝ) (g : ℕ → ℕ) :=
  ∀ r : ℕ, Cell r 1 (g r) ∧ ∀ m : ℕ, Cell r 1 m → f (g r) ≤ f m

variable {f : ℕ → ℝ} {w : ℝ} {g : ℕ → ℕ}

theorem Minimizes.grows (hg : Minimizes f g) : Tendsto g atTop atTop := by
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨b,fun i hi => ?_⟩
  exact hi.trans (Nat.lt_two_pow_self.le.trans (cell_bounds.mp (hg i).1).1)

theorem grid_sample {r k m : ℕ} (hm : Cell k 1 m) (hr : k ≤ r) :
    Cell r 1 (2^(r-k)*m) := by
  obtain ⟨hl,hu⟩ := cell_bounds.mp hm
  have hh := Nat.mul_le_mul_left ((2:ℕ)^(r-k)) hl
  have ht := Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < (2:ℕ)^(r-k))
  rw [←pow_add,Nat.sub_add_cancel hr] at hh
  rw [←pow_add,←Nat.add_assoc,Nat.sub_add_cancel hr] at ht
  exact cell_bounds.mpr ⟨hh,ht⟩

theorem Minimizes.converges (hg : Minimizes f g) (hw : 0 < w)
    (hf : Tendsto (fun n => f n-w*scaled A n) atTop (𝓝 0)) :
    Tendsto (fun r => f (g r)) atTop (𝓝 (w*digitalMin)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hu := (hf.comp hg.grows).eventually (lt_mem_nhds (sub_neg.2 hb))
    filter_upwards [hu] with r hr
    change b-w*digitalMin < f (g r)-w*scaled A (g r) at hr
    linarith [mul_le_mul_of_nonneg_left (digitalMin_le (hg r).1.pos) hw.le]
  · intro b hb
    obtain ⟨m,hm,hu⟩ : ∃ m : ℕ, 0 < m ∧ w*scaled A m < b := by
      by_contra! h
      have hh : b/w ≤ digitalMin := by
        apply le_digitalMin
        intro n hn
        rw [div_le_iff₀ hw,mul_comm]
        exact h n hn
      rw [div_le_iff₀ hw,mul_comm] at hh
      linarith
    let k := Nat.log 2 m
    have h₁ : Cell k 1 m := cell_bounds.mpr
      ⟨Nat.pow_log_le_self _ hm.ne',Nat.lt_pow_succ_log_self (by decide) _⟩
    have h₂ : Tendsto (fun i => i-k) atTop atTop := by
      refine tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n+k,fun i hi => ?_⟩)
      omega
    filter_upwards [eventually_ge_atTop k,
      ((sample_limit hf hm).comp h₂).eventually_lt_const hu] with r hr he
    exact ((hg r).2 _ (grid_sample h₁ hr)).trans_lt he

end
end Finch
