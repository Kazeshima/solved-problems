import UnitalOrders.Concavity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A first-order inequality for elementary symmetric polynomials -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
open Filter
open scoped Topology

theorem path_start (x y : ι → ℝ) : path y x 0 = x := by ext; simp [path]

theorem ratio_first {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {a : ℝ}
    (h : HasDerivAt (fun t => ratio s k (path y x t)) a 0) :
    ratio s k y - ratio s k x ≤ a := by
  refine ge_of_tendsto h.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  simp only [zero_add,path_start,smul_eq_mul]
  rw [le_inv_mul_iff₀ ht]
  linarith only [ratio_concave hk hx hy (t := t) ⟨ht.le,ht'.le⟩]

theorem log_first_at {a b d c : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (h : b - a ≤ d) :
    c * (Real.log b - Real.log a) ≤ d / a + (c * Real.log c + 1 - c) := by
  have v := Real.log_le_sub_one_of_pos (div_pos (div_pos hb ha) hc)
  rw [Real.log_div (div_pos hb ha).ne' hc.ne',Real.log_div hb.ne' ha.ne'] at v
  have z := mul_le_mul_of_nonneg_left v hc.le
  rw [mul_sub c (_ / c),mul_div_cancel₀ _ hc.ne'] at z
  have dh := div_le_div_of_nonneg_right h ha.le
  rw [← div_sub_one ha.ne'] at dh
  linarith only [z,dh]

variable [DecidableEq ι]

def flux (s : Finset ι) (x y : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => ∑ i ∈ s, (y i - x i) * elt (s.erase i) k x

theorem flux_deriv (s : Finset ι) (x y : ι → ℝ) (k : ℕ) :
    HasDerivAt (fun t => elt s k (path y x t)) (flux s x y k) 0 := by
  cases k with
  | zero => simp [flux,hasDerivAt_const]
  | succ k => simpa only [flux,path_start] using SingularTrace.Coeff.slope y x s k 0

theorem log_step {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {c : ℝ} (hc : 0 < c) :
    c * ((Real.log (elt s (k+1) y) - Real.log (elt s k y)) -
      (Real.log (elt s (k+1) x) - Real.log (elt s k x))) ≤
      flux s x y (k+1) / elt s (k+1) x - flux s x y k / elt s k x +
        (c * Real.log c + 1 - c) := by
  have hk' : k ≤ s.card := by omega
  have hu := elt_pos hk hx
  have hv := elt_pos hk hy
  have ha := elt_pos hk' hx
  have hb := elt_pos hk' hy
  have hd := (flux_deriv s x y (k+1)).div (flux_deriv s x y k)
    (by rw [path_start]; exact ha.ne')
  have h := log_first_at hc (ratio_pos hk hx) (ratio_pos hk hy) (ratio_first hk hx hy hd)
  simp only [path_start,ratio,Real.log_div hu.ne' ha.ne',Real.log_div hv.ne' hb.ne'] at h
  have e : ((flux s x y (k+1) * elt s k x - elt s (k+1) x * flux s x y k) /
      elt s k x ^ 2) / (elt s (k+1) x / elt s k x) =
      flux s x y (k+1) / elt s (k+1) x - flux s x y k / elt s k x := by
    field_simp
    ring
  rw [e] at h
  exact h

theorem log_tangent {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Real.log (elt s k y) - Real.log (elt s k x) ≤ flux s x y k / elt s k x := by
  induction k with
  | zero => simp [flux]
  | succ k ih =>
    have h := log_step hk hx hy zero_lt_one
    rw [Real.log_one] at h
    linarith only [h,ih (by omega)]

theorem tangent {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : (∑ i ∈ s, (y i - x i) * elt (s.erase i) k x) ≤ 0) :
    elt s (k+1) y ≤ elt s (k+1) x := by
  apply (Real.log_le_log_iff (elt_pos hk hy) (elt_pos hk hx)).mp
  apply sub_nonpos.mp
  exact (log_tangent hk hx hy).trans (div_nonpos_of_nonpos_of_nonneg h (elt_pos hk hx).le)

end
end UnitalOrders
