import LocalConvex.Terms

/-! The normalized solution of the scalar recurrence.
Holomorphic extension gives real analyticity on the whole open interval. -/
namespace LocalConvex
noncomputable section
open Filter Topology

def Z (k i : ℕ) (z : ℂ) := ∑' n, term k z i n
def P (k i : ℕ) (q : ℝ) : ℝ := (Z k i q).re

variable {k i n : ℕ} {q r : ℝ} {z : ℂ}

theorem diff_term (hz : ‖z‖ < 1) (k i n : ℕ) :
    DifferentiableAt ℂ (fun w => term k w i n) z := by
  induction n generalizing i with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    exact (((differentiableAt_id.pow _).neg).mul (ih (i+k+1))).div
      ((differentiableAt_const _).sub (differentiableAt_id.pow _)) (ne_den hz n)

theorem Z_analytic (hz : ‖z‖ < 1) (k i : ℕ) : AnalyticAt ℂ (Z k i) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  let U := {w : ℂ | ‖w‖ < r}
  have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hd : DifferentiableOn ℂ (Z k i) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F:= fun n w => term k w i n) (major_sum ((norm_nonneg _).trans hzr.le) hr)
      (fun n w hw => (diff_term (lt_trans hw hr) k i n).differentiableWithinAt) ho
      (fun n w hw => term_bound (le_of_lt hw) hr k i n)
  exact hd.analyticOnNhd ho z hzr

theorem P_analytic (hq : |q| < 1) (k i : ℕ) : AnalyticAt ℝ (P k i) q := by
  have hz : ‖(q:ℂ)‖ < 1 := by simpa
  have ha : AnalyticAt ℝ (Z k i) (q:ℂ) := (Z_analytic hz k i).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt q))

theorem term_sub (hz : ‖z‖ < 1) (k i n : ℕ) :
    term k z i (n+1) - term k z (i+1) (n+1) =
      -z^(i+k+2) * term k z (i+k+1) n := by
  rw [shift_term k z i 1,one_mul,← one_sub_mul,term]
  exact mul_div_cancel₀ _ (ne_den hz n)

theorem Z_rec (hz : ‖z‖ < 1) (k i : ℕ) :
    Z k i z = Z k (i+1) z - z^(i+k+2)*Z k (i+k+1) z := by
  have h := (term_sum hz k i).sub (term_sum hz k (i+1))
  have hs : (fun n => term k z i (n+1) - term k z (i+1) (n+1)) =
      fun n => -z^(i+k+2) * term k z (i+k+1) n := funext (term_sub hz _ _)
  have he := h.tsum_eq_zero_add
  simp only [Pi.sub_apply] at he
  rw [(term_sum hz k i).tsum_sub (term_sum hz k (i+1)),
      hs,tsum_mul_left,term,term,sub_self,zero_add] at he
  unfold Z
  rw [neg_mul] at he
  exact sub_eq_iff_eq_add'.mp he |>.trans (sub_eq_add_neg _ _).symm

theorem P_rec (hq : |q| < 1) (k i : ℕ) :
    P k i q = P k (i+1) q - q^(i+k+2)*P k (i+k+1) q := by
  unfold P
  rw [Z_rec (z:=(q:ℂ)) (by simpa) k i,← Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end
end LocalConvex
