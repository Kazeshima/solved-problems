import ConvexGrowth.Convergence

/-! The growth constant is the least upper bound of all the
finite-family root counts, under the same two coding hypotheses. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology

noncomputable def familyRoot (a : Block) := (a.choices:ℝ)^((a.period:ℝ)⁻¹)

theorem code_implies_supremum {A : Block → Prop} {k : ℕ}
    (hk : k ≥ 3) (hs : Stacks A k) (hc : CodeLaw A k) :
    IsLUB (familyRoot '' {a | A a}) (rate k) := by
  have hl := one_lt_rate hk
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    have hh := hs a ha
    apply le_trans (Real.rpow_le_rpow (by positivity) (hh.bound hk)
      (by positivity : 0 ≤ (a.period:ℝ)⁻¹))
    exact (Real.pow_rpow_inv_natCast (by linarith) hh.1.ne').le
  · intro t ht
    by_contra! h
    have hu : max t 1 < rate k := max_lt h hl
    obtain ⟨q,hq,hq'⟩ := exists_between hu
    have hb : ∀ a, A a → (a.choices:ℝ) ≤ (max t 1)^a.period := by
      intro a ha
      have ha' := hs a ha
      have hh := (ht (show familyRoot a ∈ familyRoot '' {b | A b} from ⟨a,ha,rfl⟩)).trans
        (le_max_left t 1)
      unfold familyRoot at hh
      have := pow_le_pow_left₀ (by positivity) hh a.period
      rwa [Real.rpow_inv_natCast_pow (by positivity) ha'.1.ne'] at this
    have h₁ := hc.eventual (le_max_right t 1) hb hq
    have h₂ := (code_implies_growth hk hs hc).eventually (lt_mem_nhds hq')
    obtain ⟨n,h₃,h₄⟩ := (h₁.and h₂).exists
    exact lt_asymm h₃ h₄

end ConvexGrowth
