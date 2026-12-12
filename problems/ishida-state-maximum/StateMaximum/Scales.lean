import StateMaximum.Window
import StateMaximum.PotentialBound

/-! The integer horizons satisfy the scale hypotheses for Lemma 7. -/

open Real StateMaximum.Allocation
noncomputable section

namespace StateMaximum.RandomBlock

theorem denom (h : ℕ) : den (Fin h) = (h:ℝ)+1 := by
  simp [den,Fintype.card_option]

namespace Window
variable {h m K : ℕ} (W : Window h m K)
include W

theorem m_real : (100000:ℝ) ≤ m := by exact_mod_cast W.large
theorem h_real : (10000:ℝ)*m ≤ h := by exact_mod_cast W.linear
theorem h_big : (10000:ℝ)*m^2 ≤ h := by exact_mod_cast W.size
theorem h_pos : (0:ℝ) < h := Nat.cast_pos.mpr W.positive

theorem gap_real : (h:ℝ)+1 ≤ cut h m K + 4*(m:ℝ) := by exact_mod_cast W.cut_lo

theorem shift_before :
    rate*((m:ℝ)-9) ≤ shift h * ((before h m:ℝ)+1) := by
  have he : (m:ℝ)-9 ≤ h := by linarith [W.m_real,W.h_real]
  have hm : ((h:ℝ)+1) * ((m:ℝ)-9) ≤ (before h m:ℝ)+1 := by
    rw [W.first_horizon]
    linarith
  have hu := mul_le_mul_of_nonneg_right hm (shift_pos h).le
  linarith only [hu,congrArg (fun z => z*((m:ℝ)-9)) (shift_scale h)]

omit W in
theorem shift_after (h m : ℕ) :
    shift h * ((after h m:ℝ)+1) ≤ rate*((m:ℝ)+9) := by
  have hm : (after h m:ℝ)+1 ≤ ((h:ℝ)+1)*((m:ℝ)+9) := by
    unfold after
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) m]
  have hu := mul_le_mul_of_nonneg_right hm (shift_pos h).le
  linarith only [hu,congrArg (fun z => z*((m:ℝ)+9)) (shift_scale h)]

theorem scales : Scales (Fin h) (cut h m K) (after h m) rate (shift h) := by
  have hc : (cut h m K:ℝ) ≤ h := by exact_mod_cast (Nat.sub_le h (m+40000+K))
  have hg : ((h:ℝ)+1)^2 - (cut h m K:ℝ)^2 ≤ 8*(m:ℝ)*(h+1) := by
    have hu := mul_le_mul
      (show (h:ℝ)+1 - cut h m K ≤ 4*m by linarith [W.gap_real])
      (show (h:ℝ)+1 + cut h m K ≤ 2*(h+1) by linarith)
      (by positivity) (by positivity)
    linarith
  have hm : 8*(m:ℝ) ≤ rate*((h:ℝ)+1) := by unfold rate; linarith [W.h_real]
  have hs : ((h:ℝ)+1)^2 - (cut h m K:ℝ)^2 ≤ rate*((h:ℝ)+1)^2 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ h+1 by positivity)]
  have he : exp (shift h * ((after h m:ℝ)+1)) ≤ exp ((m:ℝ)/2) := by
    apply exp_monotone
    refine (shift_after _ _).trans ?_
    unfold rate
    linarith [W.m_real]
  have hsq : exp ((m:ℝ)/2)^2 ≤ h := by
    rw [sq,← exp_add,add_halves]
    exact W.lo
  have hu : 8*(m:ℝ)*exp ((m:ℝ)/2) ≤ (h:ℝ)+1 := by
    have hp : (8*(m:ℝ))^2 ≤ h := by linarith [W.h_big,sq_nonneg (m:ℝ)]
    linarith only [hsq,hp,sq_nonneg (8*(m:ℝ)-exp ((m:ℝ)/2))]
  constructor
  · exact lt_trans Nat.zero_lt_one W.cut_pos
  · rw [denom]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · rw [denom]
    exact hs
  · unfold rate; norm_num
  · exact le_rfl
  · exact (shift_pos h).le
  · rw [denom,shift_scale]
  · rw [denom]
    have hv := mul_le_mul hg he (exp_nonneg _) (by positivity)
    linarith only [hv,mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ h+1 by positivity)]

end Window
end StateMaximum.RandomBlock
