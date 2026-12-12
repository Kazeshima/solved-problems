import SingularTrace.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From a single crossing to all the elementary symmetric sums -/

namespace SingularTrace
noncomputable section

open Finset
namespace Coeff

variable {ι : Type*} [DecidableEq ι]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem weighted (d e : ι → ℝ) (hd : 0 ≤ ∑ i, d i)
    {r : ℝ} (he : ∀ i, r ≤ e i)
    (h : ∀ i j, 0 < d i → d j < 0 → e j ≤ e i) :
    (∑ i, d i) * r ≤ ∑ i, d i * e i := by
  let s := univ.filter (fun j => d j < 0)
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image s e hn
    have hj0 := (mem_filter.mp hj).2
    refine le_trans (mul_le_mul_of_nonneg_left (he j) hd) ?_
    rw [sum_mul]
    refine sum_le_sum ?_
    intro i _
    rcases lt_trichotomy 0 (d i) with hi|hi|hi
    · exact mul_le_mul_of_nonneg_left (h i j hi hj0) hi.le
    · rw [← hi, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonpos_left (hmax _ (mem_filter.mpr ⟨mem_univ _,hi⟩)) hi.le
  · rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (not_lt.mp ?_)
    exact fun h0 => hn ⟨i,mem_filter.mpr ⟨mem_univ _,h0⟩⟩

/-- A single crossing of the coordinate changes propagates a sum
comparison to all elementary symmetric polynomials. We only require
the order between a gaining coordinate and a losing coordinate. -/
theorem crossing {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hs : (∑ i, g i) ≤ ∑ i, f i)
    (hc : ∀ i j, g i < f i → f j < g j → f i ≤ f j) (k : ℕ) :
    MirrorSchur.esymm g k ≤ MirrorSchur.esymm f k := by
  cases k with
  | zero => exact le_of_eq (by change elt univ 0 g = elt univ 0 f; simp)
  | succ k =>
    let F (r : ℝ) := elt univ (k+1) (path f g r)
    have df : Differentiable ℝ F := fun t => (slope f g univ k t).differentiableAt
    have m : MonotoneOn F (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) df.continuous.continuousOn df.differentiableOn
      intro t ht
      have h : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
      have ez (i : ι) : 0 ≤ path f g t i := by
        unfold path
        nlinarith only [mul_nonneg h.1 (hf i), mul_nonneg (sub_nonneg.mpr h.2) (hg i)]
      have hd : 0 ≤ ∑ i, (f i - g i) := by rw [sum_sub_distrib]; exact sub_nonneg.mpr hs
      unfold F
      rw [(slope f g univ k t).deriv]
      have hp (i : ι) := elt_nonneg (univ.erase i) k ez
      suffices hh : (∑ i, (f i - g i)) * 0 ≤
          ∑ i, (f i - g i) * elt (univ.erase i) k (path f g t) by simpa using hh
      refine weighted (fun i => f i - g i) (fun i => elt (univ.erase i) k (path f g t)) hd hp ?_
      intro i j hi hj
      refine marginals ez ?_ k
      change 0 < f i - g i at hi
      change f j - g j < 0 at hj
      have hij := hc i j (sub_pos.mp hi) (sub_neg.mp hj)
      unfold path
      nlinarith only [hij,mul_nonneg (sub_nonneg.mpr h.2) (le_of_lt hi),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2) (le_of_lt hj)]
    have r := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have p : path f g 0 = g := by funext i; simp [path]
    have q : path f g 1 = f := by funext i; simp [path]
    unfold F at r
    rw [p,q] at r
    exact r

end Coeff
end
end SingularTrace
