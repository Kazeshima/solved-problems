import SmallCoupling.Stable
import SmallCoupling.Cutoff

/-! Two-sided estimates on the product of low and high singular values. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

variable [FiniteDimensional ℂ V] {k : ℕ}

theorem low_mul_high_le (p : 0 < k) (d : k ≤ finrank ℂ V) (a b : Op V) :
    low a k * high b k ≤ ‖a*b‖ := by
  rcases (low_nonneg a p).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact norm_nonneg _
  rw [← le_div_iff₀' h]
  apply csSup_le (expands_nonempty b d)
  rintro r ⟨W,t,f⟩
  rw [le_div_iff₀' h]
  by_cases hr : 0 < r
  · rw [← le_div_iff₀ hr]
    apply Many.bound _ p
    have e : finrank ℂ (W.map b.toLinearMap) = k := by
      refine (map_dim _ ?_).trans t
      intro x hx ex
      have j := f x hx
      change b x = 0 at ex
      rw [ex,norm_zero] at j
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right j hr)
    refine ⟨_,e,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change ‖(a*b) x‖ ≤ ‖a*b‖ / r * ‖b x‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right ((a*b).le_opNorm x) hr.le).trans (by
      rw [mul_assoc,mul_comm ‖x‖]
      exact mul_le_mul_of_nonneg_left (f x hx) (norm_nonneg _))
  exact (mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt hr)).trans (norm_nonneg _)

theorem low_mul_high_ge (p : 0 < k) (d : k ≤ finrank ℂ V) (a b : Op V)
    {r : ℝ} (h : ∀ x, r * ‖x‖ ≤ ‖(b*a) x‖) : r ≤ low a k * high b k := by
  by_cases hr : 0 < r
  · have j : ∀ x, a x = 0 → x = 0 := by
      intro x hx
      have t := h x
      rw [mul_apply,hx,map_zero,norm_zero] at t
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right t hr)
    have g (t : ℝ) (e : Many a t k) : r ≤ t * high b k := by
      obtain ⟨W,w,f⟩ := e
      have ht : 0 < t := by
        obtain ⟨x,hx,t'⟩ := some_mem (w.symm ▸ p)
        have y : a x ≠ 0 := fun u => (norm_pos_iff.mp t') (j x u)
        exact pos_of_mul_pos_left ((norm_pos_iff.mpr y).trans_le (f _ hx)) t'.le
      rw [← div_le_iff₀' ht]
      apply Expands.bound _ p
      refine ⟨W.map a.toLinearMap,(map_dim _ (fun x _ => j x)).trans w,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      change r / t * ‖a x‖ ≤ ‖(b*a) x‖
      rw [div_mul_eq_mul_div,div_le_iff₀ ht]
      apply (mul_le_mul_of_nonneg_left (f x hx) hr.le).trans
      rw [mul_comm t,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) ht.le
    obtain ⟨t,ht⟩ := many_nonempty a d
    have z := pos_of_mul_pos_right (hr.trans_le (g t ht)) (Many.nonnegative ht p)
    rw [← div_le_iff₀ z]
    exact le_csInf (many_nonempty a d) (fun u hu => (div_le_iff₀ z).mpr (g u hu))
  exact (le_of_not_gt hr).trans (mul_nonneg (low_nonneg a p) (high_nonneg b p d))

end SmallCoupling
