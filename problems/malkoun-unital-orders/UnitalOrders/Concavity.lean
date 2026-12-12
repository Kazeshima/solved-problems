import UnitalOrders.Ratios

/-! # Concavity of adjacent ratios on the positive orthant -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
theorem parallel_mono {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ d) :
    parallel a b ≤ parallel a d := by
  have hd := hb.trans_le h
  rw [parallel,parallel,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]

theorem parallel_concave {a b c d t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t) * parallel a b + t * parallel c d ≤
    parallel ((1-t) * a + t * c) ((1-t) * b + t * d) := by
  have hu := sub_nonneg.mpr ht.2
  have hv := ht.1
  have hx : 0 < (1-t)*a+t*c := by
    rcases hv.eq_or_lt with h|h
    · simpa [← h] using ha
    positivity
  have hy : 0 ≤ (1-t)*b+t*d := by positivity
  have hz : 0 < (1-t)*a+t*c+((1-t)*b+t*d) := by positivity
  rw [← sub_nonneg, show parallel _ _ - _ =
    (1-t)*t*(a*d-b*c)^2/((a+b)*(c+d)*((1-t)*a+t*c+((1-t)*b+t*d))) from ?_]
  · positivity
  unfold parallel
  field_simp
  ring

theorem ratio_pos {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < ratio s k x :=
  div_pos (elt_pos hk hx) (elt_pos (by omega) hx)

theorem ratio_zero (s : Finset ι) (x : ι → ℝ) :
    ratio s 0 x = ∑ i ∈ s, x i := by
  classical
  simpa [ratio] using (euler x s 0).symm

theorem ratio_concave {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*ratio s k x + t*ratio s k y ≤ ratio s k (path y x t) := by
  classical
  induction k generalizing s with
  | zero =>
    simp only [ratio_zero, path_repr, sum_add_distrib, ← mul_sum]; exact le_rfl
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(k+2 : ℕ) by positivity)
    rw [mul_add,mul_left_comm _ (1-t), mul_left_comm _ t, ratio_formula hk hx,
      ratio_formula hk hy, ratio_formula hk (path_pos hx hy ht),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have he : k+1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    rw [path_repr]
    have hr := ratio_pos he hx
    have hs := ratio_pos he hy
    refine (parallel_concave (hx i) hr (hy i) hs ht).trans (parallel_mono ?_ ?_ (ih he))
    · rw [← path_repr]; exact path_pos hx hy ht i
    · rcases ht.1.eq_or_lt with h|h
      · simpa [← h] using hr
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr.le) (mul_pos h hs)

end
end UnitalOrders
