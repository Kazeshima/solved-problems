import UnitalOrders.Tangent

/-! # Retaining the first ratio in the tangent inequality -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
theorem elt_one (s : Finset ι) (x : ι → ℝ) : elt s 1 x = ∑ i ∈ s, x i := by
  simpa [ratio] using ratio_zero s x

variable [DecidableEq ι]

theorem log_chain {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {c : ℝ} (hc : 0 < c) :
    c * (Real.log (elt s (k+1) y) - Real.log (elt s (k+1) x) -
      Real.log ((∑ i ∈ s, y i) / ∑ i ∈ s, x i)) ≤
      flux s x y (k+1) / elt s (k+1) x -
      ((∑ i ∈ s, y i) / (∑ i ∈ s, x i) - 1) + k * (c * Real.log c + 1 - c) := by
  induction k with
  | zero =>
    have h1 : 0 < ∑ i ∈ s, x i := by rw [← elt_one]; exact elt_pos hk hx
    have h2 : 0 < ∑ i ∈ s, y i := by rw [← elt_one]; exact elt_pos hk hy
    simp only [flux,zero_add,elt_one,elt_zero,mul_one,sum_sub_distrib,Real.log_div h2.ne' h1.ne',
      div_sub_one h1.ne',sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero,le_refl]
  | succ k ih =>
    have z := log_step hk hx hy hc
    rw [Nat.cast_succ]
    linarith only [z,ih (by omega)]

theorem log_ratio_bound {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : flux s x y (k+1) ≤ 0) {t : ℝ} (ht : t = (∑ i ∈ s, y i) / (∑ i ∈ s, x i)) :
    Real.log (elt s (k+1) y / elt s (k+1) x) ≤ Real.log t + 1 - t := by
  have v := log_chain hk hx hy zero_lt_one
  rw [← ht,Real.log_one] at v
  rw [Real.log_div (elt_pos hk hy).ne' (elt_pos hk hx).ne']
  linarith only [v,div_nonpos_of_nonpos_of_nonneg h (elt_pos hk hx).le]

theorem calibrated {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : flux s x y (k+1) ≤ 0) {t : ℝ} (ht : t = (∑ i ∈ s, y i) / (∑ i ∈ s, x i))
    {c : ℝ} (hc : 0 < c) (he : k * (c-1) = 1-t) :
    elt s (k+1) y / elt s (k+1) x ≤ t * c ^ k := by
  have v := log_chain hk hx hy hc
  rw [← ht] at v
  have tx : 0 < ∑ i ∈ s, x i := by rw [← elt_one]; exact elt_pos (by omega) hx
  have ty : 0 < ∑ i ∈ s, y i := by rw [← elt_one]; exact elt_pos (by omega) hy
  have ht' : 0 < t := ht.symm ▸ div_pos ty tx
  apply (Real.log_le_log_iff (div_pos (elt_pos hk hy) (elt_pos hk hx)) (by positivity)).mp
  rw [Real.log_div (elt_pos hk hy).ne' (elt_pos hk hx).ne',Real.log_mul ht'.ne' (by positivity),
    Real.log_pow]
  apply le_of_mul_le_mul_left _ hc
  linarith only [v,he,div_nonpos_of_nonpos_of_nonneg h (elt_pos hk hx).le]

end
end UnitalOrders
