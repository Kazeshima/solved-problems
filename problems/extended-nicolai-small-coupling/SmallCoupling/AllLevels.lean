import SmallCoupling.Extend
import SmallCoupling.Reduce

/-! Limits for all vanishing levels at scale g² and separation of the remaining spectrum. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap Filter Topology

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V] {k : ℕ}

omit [Nontrivial V] in
theorem quadratic_singular (p : 0 < k) (d : k ≤ L.unperturbed) :
    Tendsto (fun g : ℝ => low (dirac (L.Q g)) k / |g|) (𝓝[≠] 0) (𝓝 (low L.effective k)) := by
  have t : k ≤ finrank ℂ L.K₀ := by rw [L.K₀_D]; exact d
  have z : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases h : a < 0
    · exact .of_forall fun _ => h.trans_le (div_nonneg (low_nonneg _ p) (abs_nonneg _))
    obtain ⟨r,ar,hr⟩ := exists_between ha
    have pr := (le_of_not_gt h).trans ar.le
    obtain ⟨c,hc,bd⟩ := L.distance
    let j := c*(r+‖L.X‖)
    have lim := (distorted_limit r (‖L.X‖*j) j).eventually (gt_mem_nhds hr)
    filter_upwards [z,near_zero j,lim] with g gn hg hlim
    by_contra! e
    have e' : low (dirac (L.Q g)) k < |g| * r := by
      rw [mul_comm,← div_lt_iff₀ (abs_pos.mpr gn)]
      exact e.trans_lt ar
    have b := many_of_lt (t.trans L.K₀.finrank_le) e'
    exact (not_le.mpr hlim) ((L.to_effective pr b hc bd gn hg).bound p)
  · intro a ha
    obtain ⟨r,hr,ra⟩ := exists_between ha
    have pr := (low_nonneg _ p).trans hr.le
    obtain ⟨C,hC⟩ := L.corrector
    have lim := (distorted_limit r ‖L.X*C‖ ‖C‖).eventually (gt_mem_nhds ra)
    filter_upwards [z,near_zero ‖C‖,lim] with g gn hg hlim
    have b := L.to_full pr (many_of_lt t hr) hC hg
    apply lt_of_le_of_lt _ hlim
    rw [div_le_iff₀ (abs_pos.mpr gn),mul_comm]
    exact b.bound p

theorem effective_positive (p : L.slow < k) (d : k ≤ L.unperturbed) :
    0 < low L.effective k := by
  apply low_pos
  · rw [L.effective_ker,(L.K₀.equivSubtypeMap (Graded.harmonics L.δ)).finrank_eq,L.residue_classes]
    exact p
  rw [L.K₀_D]
  exact d

theorem quadratic_level (p : L.slow < k) (d : k ≤ L.unperturbed) :
    0 < low L.effective k ^ 2 ∧
    Tendsto (fun g : ℝ => L.level g k / g^2) (𝓝[≠] 0) (𝓝 (low L.effective k ^ 2)) := by
  have h := (L.quadratic_singular (Nat.zero_lt_of_lt p) d).pow 2
  refine ⟨pow_pos (L.effective_positive p d) _,h.congr' ?_⟩
  exact .of_forall fun _ => by dsimp only [level]; rw [div_pow,sq_abs]

omit [Nontrivial V] in
theorem separated_level (p : L.unperturbed < k) (d : k ≤ finrank ℂ V) :
    0 < low L.D k ^ 2 ∧
    Tendsto (fun g : ℝ => L.level g k) (𝓝 0) (𝓝 (low L.D k ^ 2)) := by
  have h : Continuous (fun g : ℝ => L.D + g • L.X) := by fun_prop
  have e := ((low_continuous (Nat.zero_lt_of_lt p) d).comp h).tendsto 0
  simp only [Function.comp_apply,zero_smul,add_zero] at e
  refine ⟨pow_pos (low_pos _ p d) _,(e.pow 2).congr' ?_⟩
  exact .of_forall fun _ => by dsimp only [level]; rw [L.pencil]; rfl

end Chain
end SmallCoupling
