import SmallCoupling.Fourfold
import SmallCoupling.Levels

/-! A strict gap after the fourth largest singular value of the residue gives exact ground multiplicity. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap Filter Topology

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

/-- Multiplicity in the full Hilbert space. -/
def multiplicity (g : ℝ) := finrank ℂ (space (L.Q g) (total g n))

theorem four_lower {g : ℝ} (h : g ≠ 0) : 4 ≤ L.multiplicity g := by
  obtain ⟨v,hv,hv'⟩ := (total_spec L g).1
  have t : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have e : 0 < total g n := lt_of_lt_of_le (by positivity) ((L.lower g v hv).trans_eq hv')
  have d := L.four_dvd g e.ne'
  obtain ⟨w,hw,u⟩ := (total_spec L g).eigen
  haveI : Nontrivial (space (L.Q g) (total g n)) :=
    ⟨⟨⟨w,mem_space.mpr u⟩,0,fun z => hw (congrArg Subtype.val z)⟩⟩
  exact Nat.le_of_dvd Module.finrank_pos d

omit [Nontrivial V] in
theorem ground_low {g : ℝ} {k : ℕ} (p : 0 < k) (t : k ≤ L.multiplicity g) :
    low (dirac (L.Q g)) k ≤ Real.sqrt (total g n) := by
  let S := space (L.Q g) (total g n)
  obtain ⟨W,h⟩ := subspace_size (show k ≤ finrank ℂ S from t)
  apply Many.bound _ p
  refine ⟨_,(S.equivSubtypeMap W).finrank_eq.symm.trans h,?_⟩
  rintro _ ⟨v,_,rfl⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [L.identity_energy,mul_pow,Real.sq_sqrt (total_range _ _).1]
  exact (energy_of_eigen (mem_space.mp v.property)).le

theorem singular_ground_limit (hn : 2 ≤ n) :
    Tendsto (fun g : ℝ => Real.sqrt (total g n) / g^2)
      (𝓝[≠] 0) (𝓝 (1 / ‖L.A‖)) := by
  have p := norm_pos_iff.mpr (L.A_ne_zero hn)
  have f := L.limit_expansion.norm
  apply (L.product_limit.div f p.ne').congr'
  filter_upwards [f.eventually (lt_mem_nhds p)] with g h
  exact mul_div_cancel_right₀ _ (ne_of_gt h)

theorem eventual_fourfold (hn : 2 ≤ n) (hd : 5 ≤ finrank ℂ V)
    (gap : high L.A 5 < ‖L.A‖) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, L.multiplicity g = 4 := by
  have p : 0 < (5:ℕ) := by decide
  have t := L.limit_expansion.star
  rw [L.star_A] at t
  have f : Tendsto (fun g => high (star (L.expansion g)) 5) (𝓝[≠] 0) (𝓝 (high L.A 5)) :=
    ((high_continuous p hd).tendsto _).comp t
  have w : Tendsto (fun g : ℝ => 1-|g| * ‖L.residual‖) (𝓝[≠] 0) (𝓝 1) := by
    have d : Continuous (fun g : ℝ => 1-|g| * ‖L.residual‖) := by fun_prop
    simpa using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have pos := norm_pos_iff.mpr (L.A_ne_zero hn)
  have e : 1 / ‖L.A‖ * high L.A 5 < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one pos]
    exact gap
  have b := ((L.singular_ground_limit hn).mul f).eventually_lt w e
  filter_upwards [b,show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 from self_mem_nhdsWithin] with g bg gn
  apply le_antisymm _ (L.four_lower gn)
  by_contra! h
  change Real.sqrt (total g n) / g^2 * high (star (L.expansion g)) 5 <
    1 - |g| * ‖L.residual‖ at bg
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < g^2),mul_comm (1-_)] at bg
  exact (not_le.mpr bg) ((L.lower_singular p hd g).trans (mul_le_mul_of_nonneg_right
    (L.ground_low p h) (high_nonneg _ p hd)))

end Chain
end SmallCoupling
