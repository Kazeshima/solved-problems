import LocalConvex.Scaled

/-! Continuing a polynomial differential equation along a real interval. -/
namespace LocalConvex
noncomputable section
open Filter Topology

/-- An equation of order at most m applied to a real function. -/
def ode (m : ℕ) (p : ℕ → Polynomial ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (m+1), (p j).eval x * iteratedDeriv j f x

/-- An ODE holding on some positive interval starting at the origin. -/
def DFinite (f : ℝ → ℝ) :=
  ∃ (m : ℕ) (p : ℕ → Polynomial ℝ), p m ≠ 0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ode m p f x = 0

def cleared (m : ℕ) (p : ℕ → Polynomial ℝ) (D U : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (m+1), (p j).eval x * scaled D U n j x * D x ^ (m-j)

variable {D U f g : ℝ → ℝ} {x : ℝ} {m n : ℕ} {p : ℕ → Polynomial ℝ}

theorem ode_congr (h : f =ᶠ[𝓝 x] g) (m : ℕ) (p : ℕ → Polynomial ℝ) :
    ode m p f x = ode m p g x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(iter_congr h j).eq_of_nhds]

theorem cleared_analytic (hd : AnalyticAt ℝ D x) (hu : AnalyticAt ℝ U x)
    (m : ℕ) (p : ℕ → Polynomial ℝ) (n : ℕ) : AnalyticAt ℝ (cleared m p D U n) x := by
  refine Finset.analyticAt_sum _ (f := fun j y => (p j).eval y * scaled D U n j y *
    D y ^ (m-j)) fun j _ => ?_
  have hp : AnalyticAt ℝ (fun y => (p j).eval y) x :=
    AnalyticOnNhd.eval_polynomial (p j) x (Set.mem_univ _)
  exact (hp.mul (scaled_analytic hd hu n j)).mul (hd.pow _)

theorem cleared_zero (hd : AnalyticAt ℝ D x) (hu : AnalyticAt ℝ U x) (hdx : D x ≠ 0)
    (h : f =ᶠ[𝓝 x] fun y => U y / D y ^ n) :
    cleared m p D U n x = 0 ↔ ode m p f x = 0 := by
  have he : cleared m p D U n x = D x ^ (n+m) * ode m p f x := by
    rw [ode_congr h,cleared,ode,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [quot_iter hd hu hdx n j,show n+m = n+j+(m-j) by omega,pow_add _ (n+j)]
    field_simp
    ring
  rw [he,mul_eq_zero,or_iff_right (pow_ne_zero _ hdx)]

theorem ode_continue
    (hd : AnalyticOnNhd ℝ D (Set.Ioo 0 1)) (hu : AnalyticOnNhd ℝ U (Set.Ioo 0 1))
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), D t ≠ 0 ∧ f t = U t / D t)
    (ho : ∀ᶠ t in 𝓝[>] (0:ℝ), ode m p f t = 0)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hx' : D x ≠ 0) : ode m p (U / D) x = 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), D t ≠ 0 ∧ f t = U t / D t ∧
      ode m p f t = 0 ∧ t < 1 := by
    filter_upwards [hf,ho,h₂] with t ht ht' ht''
    exact ⟨ht.1,ht.2,ht',ht''⟩
  have h₄ := eventually_nhdsWithin_iff.mp h₃
  obtain ⟨z,hz,hz'⟩ := (h₁.and ((eventually_eventually_nhds.mpr h₄).filter_mono
    nhdsWithin_le_nhds)).exists
  have he : cleared m p D U 1 =ᶠ[𝓝 z] fun _ => 0 := by
    have hh := hz'.and (lt_mem_nhds hz)
    filter_upwards [eventually_eventually_nhds.mpr hh] with t ht
    obtain ⟨hn,_,ht₁,ht₂⟩ := ht.self_of_nhds.1 ht.self_of_nhds.2
    have hr : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht.self_of_nhds.2,ht₂⟩
    refine (cleared_zero (hd t hr) (hu t hr) hn (n:=1) (f:=f) ?_).mpr ht₁
    filter_upwards [ht] with y hy
    simpa only [pow_one] using (hy.1 hy.2).2.1
  have hA : AnalyticOnNhd ℝ (cleared m p D U 1) (Set.Ioo 0 1) :=
    fun t ht => cleared_analytic (hd t ht) (hu t ht) _ _ _
  have hz₀ : z ∈ Set.Ioo (0:ℝ) 1 := ⟨hz,(hz'.self_of_nhds hz).2.2.2⟩
  have ht := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioo hz₀ he hx
  exact (cleared_zero (hd x hx) (hu x hx) hx' (n:=1) (f:=U / D) (by simp [Pi.div_def])).mp ht

end
end LocalConvex
