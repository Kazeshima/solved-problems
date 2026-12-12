import ConvexGrowth.FrameLimit
import ConvexGrowth.Overlap

/-! Sharp finite lower approximants from the two-entry overlap. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology
noncomputable section

def scaled (k m : ℕ) := (frameCount k (m+2) : ℝ)^((m:ℝ)⁻¹)

variable {A : Block → Prop} {k m : ℕ}

theorem overlap_power (k m l b : ℕ) :
    frameCount k (m+2) ^ b ≤ frameCount k (l+m*b+2) := by
  induction b with
  | zero => simpa using frame_pos k (by omega : 2 ≤ l+2)
  | succ b ih =>
    rw [pow_succ,Nat.mul_succ,← Nat.add_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (overlap_mul k _ _)

theorem overlap_copies (k : ℕ) (hm : 0 < m) :
    Copies (frameCount k) m (frameCount k (m+2)) := by
  refine ⟨hm,2,?_⟩
  intro b _ n hn
  have hh := overlap_power k m (n-m*(2*b)-2) (2*b)
  rwa [show n-m*(2*b)-2+m*(2*b)+2 = n by omega] at hh

theorem scaled_bound (hk : k ≥ 3) (hm : 0 < m) :
    scaled k m ≤ rate k := by
  have hp := one_lt_rate hk
  have hh := (to_repeat (overlap_copies k hm)).bound hk
  apply le_trans (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ (m:ℝ)⁻¹))
  exact (Real.pow_rpow_inv_natCast (by linarith) hm.ne').le

theorem frame_scaled (k : ℕ) (hm : 0 < m) : frameRoot k (m+2) ≤ scaled k m := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast frame_pos k (by omega : 2 ≤ m+2)
  · rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show m ≤ m+2 by omega))

theorem scaled_growth (hk : k ≥ 3) (hs : FramedStacks A k) (hc : CodeLaw A k) :
    Tendsto (scaled k) atTop (𝓝 (rate k)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    have hh := (framed_growth hk hs hc).eventually (lt_mem_nhds hq)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    filter_upwards [eventually_ge_atTop (N+1)] with m hm
    exact lt_of_lt_of_le (hN (m+2) (by omega)) (frame_scaled k (by omega))
  · intro q hq
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    exact (scaled_bound hk hm).trans_lt hq

theorem scaled_supremum (hk : k ≥ 3) (hs : FramedStacks A k) (hc : CodeLaw A k) :
    IsLUB (scaled k '' {m | 0 < m}) (rate k) := by
  constructor
  · rintro _ ⟨m,hm,rfl⟩
    exact scaled_bound hk hm
  · intro q hq
    by_contra! h
    have h₁ := (scaled_growth hk hs hc).eventually (lt_mem_nhds h)
    obtain ⟨m,hm,hm'⟩ := (h₁.and (eventually_ge_atTop (1:ℕ))).exists
    have := hq (show scaled k m ∈ scaled k '' {m | 0 < m} from ⟨m,hm',rfl⟩)
    exact not_lt.mpr this hm

end
end ConvexGrowth
