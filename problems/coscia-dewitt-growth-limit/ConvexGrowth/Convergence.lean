import ConvexGrowth.Capacity

/-! Reduction of the analytic growth assertion to the finite
combinatorial coding statement proved in the accompanying paper. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology

def CodeLaw (A : Block → Prop) (k : ℕ) :=
  ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, FiniteCode A k r n

def Stacks (A : Block → Prop) (k : ℕ) :=
  ∀ a, A a → Repeatable k a.period a.choices

variable {A : Block → Prop} {k r n : ℕ} {x q : ℝ}

theorem choose_precision (hx : 1 ≤ x) (hq : x < q) :
    ∃ r : ℕ, 0 < r ∧ 2 * x ^ (r+1) < q^r := by
  have hp : 0 < x := by linarith
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2 * x) ((one_lt_div hp).mpr hq)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hr
  refine ⟨r,?_,?_⟩
  · by_contra! h
    rw [show r=0 by omega, pow_zero,pow_zero] at hr
    linarith
  · rw [pow_succ',← mul_assoc]
    exact hr

theorem FiniteCode.root_le (hx : 1 ≤ x) (hb : ∀ a, A a → (a.choices:ℝ) ≤ x^a.period)
    (hc : FiniteCode A k r n) (hn : 0 < n) (hr : 0 < r) (hq : x < q)
    (h : 2 * x ^ (r+1) < q^r) :
    rootCount k n ≤ q := by
  have hp : 0 < q := by linarith
  have hl : 0 < x := by linarith
  have hh := (hc.bound hx hb hr).trans (pow_le_pow_left₀ (by positivity) h.le n)
  rw [← pow_mul,Nat.mul_comm,pow_mul] at hh
  have ht := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr.ne').mp hh
  apply le_trans (Real.rpow_le_rpow (by positivity) ht (by positivity : 0 ≤ (n:ℝ)⁻¹))
  exact (Real.pow_rpow_inv_natCast hp.le hn.ne').le

theorem CodeLaw.eventual (hc : CodeLaw A k) (hx : 1 ≤ x)
    (hb : ∀ a, A a → (a.choices:ℝ) ≤ x^a.period) (hq : x < q) :
    ∀ᶠ n : ℕ in atTop, rootCount k n < q := by
  obtain ⟨s,hs,hsq⟩ := exists_between hq
  obtain ⟨r,hr,ht⟩ := choose_precision hx hs
  filter_upwards [hc r hr,eventually_ge_atTop (1:ℕ)] with n hn hn'
  exact (hn.root_le hx hb hn' hr hs ht).trans_lt hsq

theorem code_implies_growth (hk : k ≥ 3) (hs : Stacks A k) (hc : CodeLaw A k) :
    Tendsto (rootCount k) atTop (𝓝 (rate k)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    obtain ⟨s,hqs,hs⟩ := exists_between hq
    have hh := (le_liminf_iff' (root_upper_bdd (by omega : 1 ≤ k)).isCoboundedUnder_ge
      (root_lower_bdd k)).mp (le_refl (rate k)) s hs
    exact hh.mono (fun _ hu => hqs.trans_le hu)
  · exact fun _ hq => hc.eventual (one_lt_rate hk).le (fun a ha => (hs a ha).bound hk) hq

end ConvexGrowth
