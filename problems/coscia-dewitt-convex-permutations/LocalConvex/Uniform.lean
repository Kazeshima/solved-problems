import LocalConvex.Tail

/-! Uniform convergence to one as the index tends to infinity. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {k i : ℕ} {q r : ℝ} {z : ℂ}

def majorTail (r : ℝ) : ℝ := ∑' n, major r (n+1)

theorem term_tail_bound (hz : ‖z‖ ≤ r) (hr : r < 1) (k i n : ℕ) :
    ‖term k z i (n+1)‖ ≤ r^i * major r (n+1) := by
  have he := shift_term k z 0 i (n+1)
  rw [zero_add] at he
  rw [he,norm_mul,norm_pow]
  have hi : i ≤ i*(n+1) := by rw [Nat.mul_succ]; omega
  have h₁ := pow_le_pow_of_le_one (norm_nonneg _) (hz.trans hr.le) hi
  exact mul_le_mul (h₁.trans (pow_le_pow_left₀ (norm_nonneg _) hz _))
    (term_bound hz hr _ _ _) (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hz) _)

theorem tail_bound (hq : |q| ≤ r) (hr : r < 1) (k i : ℕ) :
    |P k i q - 1| ≤ r^i * majorTail r := by
  have hz : ‖(q:ℂ)‖ ≤ r := by simpa
  have hsum := term_sum (hz.trans_lt hr) k i
  have hb : Summable (fun n => r^i * major r (n+1)) :=
    ((summable_nat_add_iff 1).mpr (major_sum ((abs_nonneg _).trans hq) hr)).mul_left _
  calc
    _ ≤ ‖Z k i q - 1‖ := Complex.abs_re_le_norm _
    _ = ‖∑' n, term k (q:ℂ) i (n+1)‖ := by rw [Z,hsum.tsum_eq_zero_add,term,add_sub_cancel_left]
    _ ≤ ∑' n, ‖term k (q:ℂ) i (n+1)‖ :=
      norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum).norm
    _ ≤ ∑' n, r^i * major r (n+1) :=
      ((summable_nat_add_iff 1).mpr hsum).norm.tsum_le_tsum (term_tail_bound hz hr k i) hb
    _ = _ := by rw [tsum_mul_left,majorTail]

theorem P_limit (hq : |q| < 1) (k : ℕ) : Tendsto (fun i => P k i q) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).mul_const (majorTail |q|)
  rw [zero_mul] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  rw [Real.dist_eq]
  exact (tail_bound (q:=q) le_rfl hq k i).trans_lt hi

theorem positive_tail (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ q : ℝ, |q| ≤ r → 0 < P k i q := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (majorTail r)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨n,fun i hi q hq => ?_⟩
  have ht := abs_lt.mp ((tail_bound hq hr' k i).trans_lt (hn i hi))
  linarith

end
end LocalConvex
