import ConvexGrowth.FrameCopies

/-! The finite objects may be restricted to complete permutations
with both pairs fixed whenever the stack maps land in that subfamily. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology

variable {A : Block → Prop} {k : ℕ}

theorem framed_growth (hk : k ≥ 3) (hs : FramedStacks A k) (hc : CodeLaw A k) :
    Tendsto (frameRoot k) atTop (𝓝 (rate k)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    have hu := max_lt hq (one_lt_rate hk)
    obtain ⟨x,hx,hx'⟩ := exists_between hu
    have hl := code_implies_supremum hk hs.stacks hc
    obtain ⟨a,ha,ha'⟩ : ∃ a, A a ∧ x < familyRoot a := by
      by_contra! h
      have hh : rate k ≤ x := by
        apply hl.2
        rintro _ ⟨a,ha,rfl⟩
        exact h a ha
      exact not_lt.mpr hh hx'
    have h₀ : 1 < x := (le_max_right q 1).trans_lt hx
    have hh := hs a ha
    unfold familyRoot at ha'
    rw [← pow_lt_pow_iff_left₀ (by linarith) (by positivity) hh.1.ne',
      Real.rpow_inv_natCast_pow (by positivity) hh.1.ne'] at ha'
    exact (hh.eventual h₀ ha').mono (fun n hn => ((le_max_left q 1).trans_lt hx).trans_le hn)
  · intro q hq
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact (frame_bound hk hn).trans_lt hq

theorem framed_supremum (hk : k ≥ 3) (hs : FramedStacks A k) (hc : CodeLaw A k) :
    IsLUB (frameRoot k '' {m | 2 ≤ m}) (rate k) := by
  constructor
  · rintro _ ⟨m,hm,rfl⟩
    exact frame_bound hk hm
  · intro q hq
    by_contra! h
    have h₁ := (framed_growth hk hs hc).eventually (lt_mem_nhds h)
    obtain ⟨m,hm,hm'⟩ := (h₁.and (eventually_ge_atTop (2:ℕ))).exists
    have := hq (show frameRoot k m ∈ frameRoot k '' {m | 2 ≤ m} from ⟨m,hm',rfl⟩)
    exact not_lt.mpr this hm

end ConvexGrowth
