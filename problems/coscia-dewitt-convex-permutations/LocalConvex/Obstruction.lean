import LocalConvex.Clearing

/-! Local behavior at poles of the continued quotient. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {D U f : ℝ → ℝ} {a : ℝ} {m n : ℕ} {p : ℕ → Polynomial ℝ}

/-- The cleared operator retains only its highest-order term at a zero of D. -/
theorem leading (hd : D a = 0) :
    cleared m p D U n a = (p m).eval a * scaled D U n m a := by
  rw [cleared,Finset.sum_range_succ]
  have hz : ∑ j ∈ Finset.range m, (p j).eval a * scaled D U n j a * D a ^ (m-j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have he := Finset.mem_range.mp hj
    rw [hd,zero_pow (by omega : m-j ≠ 0),mul_zero]
  rw [hz,zero_add,Nat.sub_self,pow_zero,mul_one]

/-- At a pole the leading coefficient of any annihilating operator vanishes. -/
theorem pole_forces (hd : AnalyticAt ℝ D a) (hu : AnalyticAt ℝ U a)
    (hz : D a = 0) (hn : U a ≠ 0) (hne : ¬∀ᶠ z in 𝓝 a, D z = 0)
    (ho : ∀ᶠ z in 𝓝 a, D z ≠ 0 → ode m p (U / D) z = 0) : (p m).eval a = 0 := by
  obtain ⟨n,g,hg,hg',he⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hn' : 0 < n := by
    by_contra! h
    have hh := he.self_of_nhds
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_smul,hz] at hh
    exact hg' hh.symm
  let T := fun z : ℝ => z - a
  have ht : AnalyticAt ℝ T a := analyticAt_id.sub analyticAt_const
  have ht' : T a = 0 := sub_self _
  have ht'' : deriv T a ≠ 0 := by
    change deriv (fun z => id z - a) a ≠ 0
    rw [deriv_sub_const,deriv_id]
    exact one_ne_zero
  have hv := hu.div hg hg'
  have hv' : (U / g) a ≠ 0 := div_ne_zero hn hg'
  have hc := cleared_analytic ht hv m p n
  have hh : ∀ᶠ z in 𝓝[≠] a, cleared m p T (U / g) n z = 0 := by
    have hl : ∀ᶠ z in 𝓝 a, (U / D) z = (U / g) z / T z ^ n := by
      filter_upwards [he] with z hz'
      rw [Pi.div_apply,Pi.div_apply,hz',smul_eq_mul,div_div]
      simp only [T,mul_comm]
    have hx : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
    filter_upwards [hx,he.filter_mono nhdsWithin_le_nhds,ho.filter_mono nhdsWithin_le_nhds,
      ht.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hg').filter_mono nhdsWithin_le_nhds,
      hl.eventually_nhds.filter_mono nhdsWithin_le_nhds] with z hz₁ hz₂ hz₃ hz₄ hz₅ hz₆ hz₇
    have htz : T z ≠ 0 := sub_ne_zero.mpr hz₁
    refine (cleared_zero hz₄ hz₅ htz (f:=U / D) (n:=n) hz₇).mpr (hz₃ ?_)
    rw [hz₂,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ htz) hz₆
  have hzero := (hc.frequently_zero_iff_eventually_zero.mp hh.frequently).self_of_nhds
  rw [leading ht'] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (scaled_ne ht' ht'' hv' hn' _)

theorem avoid_finite (s : Set ℝ) (hs : s.Finite) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ s, x < 1 → x ≤ r := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨r,hr,hr',hh⟩ := ih
    rcases lt_or_ge a 1 with ha | ha
    · refine ⟨max r a, hr.trans_le (le_max_left _ _), max_lt hr' ha, ?_⟩
      intro x hx hx'
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact le_max_right _ _
      · exact (hh x hx hx').trans (le_max_left _ _)
    · refine ⟨r,hr,hr',?_⟩
      intro x hx hx'
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact False.elim (not_le.mpr hx' ha)
      · exact hh x hx hx'

theorem not_DFinite
    (hd : AnalyticOnNhd ℝ D (Set.Ioo 0 1)) (hu : AnalyticOnNhd ℝ U (Set.Ioo 0 1))
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), D t ≠ 0 ∧ f t = U t / D t)
    (hp : ∀ r : ℝ, 0 < r → r < 1 → ∃ t, r < t ∧ t < 1 ∧ D t = 0 ∧ 0 < U t) :
    ¬ DFinite f := by
  rintro ⟨m,p,hm,ho⟩
  obtain ⟨r,hr,hr',hh⟩ := avoid_finite _ (Polynomial.finite_setOf_isRoot hm)
  obtain ⟨a,ha,ha',hz,hn⟩ := hp r hr hr'
  have hx : a ∈ Set.Ioo (0:ℝ) 1 := ⟨hr.trans ha,ha'⟩
  have hi := isOpen_Ioo.mem_nhds hx
  have hne : ¬∀ᶠ z in 𝓝 a, D z = 0 := by
    intro he
    have he' := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hx he
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,hz₁,hz₂,hz₃⟩ := (hf.and (h₁.and h₂)).exists
    exact hz₁.1 (he' (show z ∈ Set.Ioo (0:ℝ) 1 from ⟨hz₂,hz₃⟩))
  apply not_le.mpr ha
  refine hh a (pole_forces (m:=m) (p:=p) (hd a hx) (hu a hx) hz hn.ne' hne ?_) ha'
  filter_upwards [hi] with z h
  exact ode_continue hd hu hf ho h

end
end LocalConvex
