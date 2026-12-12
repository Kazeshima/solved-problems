import SmallCoupling.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Positive fractional substitutions for finite interval and half-line sign tests. -/

noncomputable section
namespace SmallCoupling.Sign

variable {a b d e : ℝ} {w : ℝ → ℝ} {n r : ℕ} {c : ℕ → ℝ}

/-- u ↦ (a + b u)/(d + e u), with positive denominator at zero. -/
def frac (a b d e u : ℝ) := (a+b*u)/(d+e*u)

theorem reaches (hd : 0 < d) (he : 0 ≤ e)
    {x : ℝ} (l : a < d*x) (h : e*x < b) :
    ∃ u : ℝ, 0 < u ∧ frac a b d e u = x := by
  let u := (d*x-a)/(b-e*x)
  have p := div_pos (sub_pos.mpr l) (sub_pos.mpr h)
  have t : u*(b-e*x) = d*x-a := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  refine ⟨u,p,?_⟩
  have pos : 0 < d+e*u := add_pos_of_pos_of_nonneg hd (mul_nonneg he p.le)
  rw [frac,div_eq_iff pos.ne']
  linear_combination t

theorem excluded (hd : 0 < d) (he : 0 ≤ e)
    (test : ∀ u : ℝ, 0 < u → w (frac a b d e u) = 0 → eval n c u = 0)
    (h : ∀ i ≤ n, 0 ≤ c i) (j : ∃ i ≤ n, 0 < c i)
    {x : ℝ} (l : a < d*x) (k : e*x < b) : w x ≠ 0 := by
  obtain ⟨u,p,rfl⟩ := reaches hd he l k
  exact fun z => (no_root h j p).ne' (test u p z)

theorem isolated (hd : 0 < d) (he : 0 ≤ e)
    (test : ∀ u : ℝ, 0 < u → w (frac a b d e u) = 0 → eval n c u = 0)
    (h : Single n r c) {x y : ℝ}
    (l : a < d*x) (k : e*x < b) (s : a < d*y) (z : e*y < b)
    (u : w x = 0) (v : w y = 0) : x = y := by
  obtain ⟨i,p,rfl⟩ := reaches hd he l k
  obtain ⟨j,q,rfl⟩ := reaches hd he s z
  rw [h.unique p q (test _ p u) (test _ q v)]

end SmallCoupling.Sign
