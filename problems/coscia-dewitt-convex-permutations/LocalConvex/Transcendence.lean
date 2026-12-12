import LocalConvex.Main
import LocalConvex.Power
import LocalConvex.Cauchy

/-! The algebraicity question in the paragraph immediately before
Conjecture 6.1 also follows directly from the pole witnesses. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

variable {k m : ℕ} {p : ℕ → Polynomial ℝ}

def homogenized (k m : ℕ) (p : ℕ → Polynomial ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (m+1), (p j).eval x * num k x ^ j * den k x ^ (m-j)

theorem homogeneous_relation (hk : k ≤ 2) (hk' : 1 ≤ k)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), ∑ j ∈ Finset.range (m+1), (p j).eval x * F k x ^ j = 0) :
    Set.EqOn (homogenized k m p) 0 (Set.Ioo (-1) 1) := by
  have ha : AnalyticOnNhd ℝ (homogenized k m p) (Set.Ioo (-1) 1) := by
    intro x hx
    refine Finset.analyticAt_sum _ (f := fun j y => (p j).eval y * num k y ^ j *
      den k y ^ (m-j)) fun j _ => ?_
    have hp : AnalyticAt ℝ (fun y => (p j).eval y) x :=
      AnalyticOnNhd.eval_polynomial (p j) x (Set.mem_univ _)
    have hq : |x| < 1 := abs_lt.mpr hx
    exact (hp.mul ((num_analytic hq k).pow _)).mul ((den_analytic hq k).pow _)
  apply ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
    (show (0:ℝ) ∈ Set.Ioo (-1) 1 by constructor <;> norm_num)
  refine Frequently.filter_mono (Eventually.frequently ?_) (nhdsGT_le_nhdsNE 0)
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,h₂,h.filter_mono nhdsWithin_le_nhds] with x hx hx' hh
  have hd := den_ne hk hk' hx.le (by linarith)
  have hf := quotient hk hk' hx.le (by linarith)
  rw [← mul_zero (den k x ^ m),← hh,Finset.mul_sum,homogenized]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : den k x ^ m = den k x ^ j * den k x ^ (m-j) := by
    rw [← pow_add,Nat.add_sub_of_le hj']
  rw [he,hf,div_pow]
  field_simp
  ring

theorem transcendental (K : Type*) [Field K] [CharZero K] (k : ℕ) (hk : k = 1 ∨ k = 2) :
    Transcendental (Polynomial K) (seriesOver K (count k)) := by
  intro h
  have h₁ : k ≤ 2 := by omega
  have h₂ : 1 ≤ k := by omega
  obtain ⟨m,p,hm,hp⟩ := algebraic_real _ h
  have he := homogeneous_relation h₁ h₂ ((count_represents h₁).relation m p hp)
  obtain ⟨r,hr,hr',hh⟩ := avoid_finite _ (Polynomial.finite_setOf_isRoot hm)
  obtain ⟨a,ha,ha',hz,hn⟩ := poles h₁ h₂ hr hr'
  have hu : homogenized k m p a = 0 :=
    he (show a ∈ Set.Ioo (-1:ℝ) 1 from ⟨by linarith,ha'⟩)
  rw [homogenized,Finset.sum_range_succ] at hu
  have hs : ∑ j ∈ Finset.range m, (p j).eval a * num k a ^ j * den k a ^ (m-j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [hz,zero_pow (by omega : m-j ≠ 0),mul_zero]
  rw [hs,zero_add,Nat.sub_self,pow_zero,mul_one] at hu
  exact not_le.mpr ha (hh a ((mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ hn.ne')) ha')

end
end LocalConvex
