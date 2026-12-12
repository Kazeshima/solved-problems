import ConvexPatterns.FloorRate

/-! The numerical implication of a family of arbitrarily long even stacks. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology
noncomputable section

def rate (k : ℕ) := liminf (rootCount k) atTop

/-- Distinct choices in each of 2b copies of a block of period m,
with any amount of padding beyond one fixed startup cost. -/
def Copies (c : ℕ → ℕ) (m F : ℕ) :=
  0 < m ∧ ∃ P : ℕ, ∀ b : ℕ, 0 < b → ∀ n, P + m*(2*b) ≤ n →
    F^(2*b) ≤ c n

def Repeatable (k m F : ℕ) := Copies (LocalConvex.count k) m F

variable {k m F P n : ℕ} {t : ℝ}

theorem one_lt_rate (hk : k ≥ 3) : 1 < rate k := by
  apply lt_of_lt_of_le _ (liminf_bound (h:=2) (by decide) (by omega : 2*2 ≤ k+1))
  apply Real.one_lt_rpow
  · exact_mod_cast (show 1 < Nat.factorial 2 by decide)
  · positivity

theorem block_index (P : ℕ) (hm : 0 < m) (x : ℕ) (hn : P + m*(2*(x+1)) ≤ n) :
    ∃ b : ℕ, 0 < b ∧ x ≤ 2*b ∧ P+m*(2*b) ≤ n ∧ n ≤ P+m*2+m*(2*b) := by
  let d := m * 2
  have hd : 0 < d := by unfold d; omega
  have h₁ : P + d*(x+1) ≤ n := by simpa only [d,Nat.mul_assoc] using hn
  have h₂ := Nat.mod_lt (n-P) hd
  have h₃ := Nat.div_add_mod (n-P) d
  let b := (n-P)/d
  have hh : x+1 ≤ b := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  refine ⟨b,by omega,by omega,?_⟩
  rw [← Nat.mul_assoc m 2]
  change P+d*b ≤ n ∧ n ≤ P+d+d*b
  change d*b + (n-P)%d = n-P at h₃
  omega

theorem Copies.eventual {c : ℕ → ℕ} (hr : Copies c m F) (ht : 1 < t) (hf : t^m < F) :
    ∀ᶠ n : ℕ in atTop, t ≤ (c n : ℝ)^((n:ℝ)⁻¹) := by
  obtain ⟨hm,P,hp⟩ := hr
  have ht' : 0 < t := by linarith
  have ht'' : 0 < t^m := by positivity
  have hl : 1 < (F:ℝ)/t^m := (one_lt_div ht'').mpr hf
  obtain ⟨x,hx⟩ := pow_unbounded_of_one_lt (t^(P+m*2)) hl
  filter_upwards [eventually_ge_atTop (P + m*(2*(x+1))),eventually_ge_atTop (1:ℕ)] with n hn hn'
  obtain ⟨b,hb,hb',h₁,h₂⟩ := block_index P hm x hn
  have hs := le_trans hx.le (pow_le_pow_right₀ hl.le hb')
  rw [div_pow,le_div_iff₀ (by positivity)] at hs
  have ha : t^n ≤ (c n : ℝ) := by
    apply le_trans (pow_le_pow_right₀ ht.le h₂)
    rw [pow_add,pow_mul t m]
    exact hs.trans (by exact_mod_cast hp b hb n h₁)
  rw [← Real.pow_rpow_inv_natCast ht'.le (by omega : n ≠ 0)]
  exact Real.rpow_le_rpow (by positivity) ha (by positivity)

theorem Repeatable.eventual (hr : Repeatable k m F) (ht : 1 < t) (hf : t^m < F) :
    ∀ᶠ n : ℕ in atTop, t ≤ rootCount k n :=
  Copies.eventual hr ht hf

theorem Repeatable.bound (hr : Repeatable k m F) (hk : k ≥ 3) : (F:ℝ) ≤ rate k ^ m := by
  have hlam := one_lt_rate hk
  by_contra! h
  have hh : rate k < (F:ℝ)^((m:ℝ)⁻¹) := by
    rw [← pow_lt_pow_iff_left₀ (by linarith) (by positivity) hr.1.ne',
      Real.rpow_inv_natCast_pow (by positivity) hr.1.ne']
    exact h
  obtain ⟨q,hq,hq'⟩ := exists_between hh
  have hq₁ : 1 < q := hlam.trans hq
  have hf : q^m < F := by
    rw [← pow_lt_pow_iff_left₀ (by linarith) (by positivity) hr.1.ne',
      Real.rpow_inv_natCast_pow (by positivity) hr.1.ne'] at hq'
    exact hq'
  have hu := frequently_lt_of_liminf_lt (root_upper_bdd (by omega : 1 ≤ k)).isCoboundedUnder_ge hq
  obtain ⟨n,hl,hr'⟩ := (hu.and_eventually (hr.eventual hq₁ hf)).exists
  exact not_lt.mpr hr' hl

end
end ConvexGrowth
