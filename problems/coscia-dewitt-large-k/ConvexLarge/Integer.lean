import ConvexLarge.TableBound
import ConvexLarge.Capacity

/-! Uniform bounds for all k above explicit thresholds in t. -/
namespace ConvexLarge
open ConvexGrowth Real

variable {t k : ℕ}

theorem lower_scale (ht : 2 ≤ t) (hk : 3 ≤ k) (hb : 48*(t:ℝ)^4*log t ≤ k) :
    -(23/(t:ℝ)) ≤ log (rate k/k) := by
  let c := capacity t
  let s := 2*radius t c k+1
  have hc : 0 < c := capacity_pos t
  have ht' : 0 < t := by omega
  have he : t^2 ≤ radius t c k := radius_ge (scale_budget ht hb)
  have he' : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht'
  have hu : (t+1)*quantum t c ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right he' 1)).trans (scale_budget ht hb)
  have htℝ : (0:ℝ) < t := by exact_mod_cast ht'
  have hcℝ : (0:ℝ) < c := by exact_mod_cast hc
  have hsℝ : (0:ℝ) < s := by unfold s; positivity
  have ha : 13*(t:ℝ)/s ≤ 7/t := by
    have hh : 2*(t:ℝ)^2 ≤ s := by exact_mod_cast (show 2*t^2 ≤ s by unfold s; omega)
    rw [div_le_div_iff₀ hsℝ htℝ]
    nlinarith
  have hd : (4+3*log t + log c)/c ≤ 13/(t:ℝ) := by
    rw [div_le_div_iff₀ hcℝ htℝ]
    obtain ⟨hl,_,hq⟩ := capacity_bounds ht
    have hh : 4+3*log t+log c ≤ 13*log t := by
      unfold c; linarith [half_log ht]
    exact (mul_le_mul_of_nonneg_right hh htℝ.le).trans (by unfold c; linarith)
  apply le_trans _ (Flat.log_lower ht' hc hk hu)
  change _ ≤ -(3/(t:ℝ)+13*t/(s:ℝ)+(4+3*log t+log c)/c)
  apply neg_le_neg
  apply le_trans (add_le_add (add_le_add le_rfl ha) hd)
  rw [← add_div,← add_div]
  norm_num

theorem upper_scale (ht : 2 ≤ t) (hk : 3 ≤ k) (hb : (t:ℝ)^2*log t ≤ k) :
    log (upper k/k) ≤ 14/(t:ℝ) := by
  have htℝ : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (0:ℝ) < t := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : (0:ℝ) < capacity t := by exact_mod_cast capacity_pos t
  obtain ⟨hl,hu,hh⟩ := capacity_bounds ht
  have hd := half_log ht
  have hv : 1 ≤ (t:ℝ)*log t :=
    le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul htℝ hd (by norm_num) ht'.le)
  have ha : 5*(capacity t:ℝ)/k ≤ 10/t := by
    rw [div_le_div_iff₀ hk' ht']
    linarith only [hb,mul_le_mul_of_nonneg_right hu ht'.le,mul_le_mul_of_nonneg_right hv ht'.le]
  have hl' : (1+log (capacity t))/capacity t ≤ 4/(t:ℝ) := by
    rw [div_le_div_iff₀ hc ht']
    have hv' : 1+log (capacity t) ≤ 4*log t := by linarith
    linarith only [hl,mul_le_mul_of_nonneg_right hv' ht'.le]
  apply le_trans (log_upper hk (capacity_pos t))
  apply le_trans (add_le_add ha hl')
  rw [← add_div]
  norm_num

end ConvexLarge
