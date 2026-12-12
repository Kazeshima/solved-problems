import Finch.Universal
import Finch.Normalized

namespace Finch

noncomputable section

open Filter Topology

variable {q r s n : ℕ} {a f h : ℕ → ℕ}

theorem Cascade.profile_error (c : Cascade q a) (d : Drift q f h)
    (hn : n ≤ 2^r) (hs : s ≤ r) (hb : budget h r ≤ 2^s) :
    |(f n:ℝ)-a n| / ((q:ℝ)+1)^r ≤ ((q:ℝ)/(q+1))^(r-s) := by
  obtain ⟨hl,hu⟩ := c.modulus d hn hs hb
  have he : |(f n:ℝ)-a n| ≤ (q:ℝ)^(r-s)*(q+1)^s := by
    have hl' : (f n:ℝ) ≤ a n + (q:ℝ)^(r-s)*(q+1)^s := by exact_mod_cast hl
    have hu' : (a n:ℝ) ≤ f n + (q:ℝ)^(r-s)*(q+1)^s := by exact_mod_cast hu
    rw [abs_le]
    constructor <;> linarith
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : ((q:ℝ)+1)^r = (q+1)^s*(q+1)^(r-s) := by
    rw [←pow_add,Nat.add_sub_of_le hs]
  rw [he',←mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem Cascade.uniform (c : Cascade q a) (d : Drift q f h)
    (hb : Tendsto (fun r : ℕ => (budget h r:ℝ)/2^r) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ n ≤ 2^r, |(f n:ℝ)-a n|/((q:ℝ)+1)^r < ε := by
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (q:ℝ)/(q+1)) (by rw [div_lt_one (by positivity)]; linarith)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hh := hb.eventually_le_const (by positivity : 0 < 1/(2:ℝ)^k)
  filter_upwards [hh,eventually_ge_atTop k] with r hu hr
  intro n hn
  have hl : budget h r ≤ 2^(r-k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (2:ℝ)^r = 2^(r-k)*2^k by rw [←pow_add,Nat.sub_add_cancel hr]] at hu
    exact_mod_cast le_of_mul_le_mul_right hu (by positivity)
  have he := c.profile_error d hn (Nat.sub_le r k) hl
  rw [show r-(r-k) = k by omega] at he
  exact he.trans_lt hk

end
end Finch
