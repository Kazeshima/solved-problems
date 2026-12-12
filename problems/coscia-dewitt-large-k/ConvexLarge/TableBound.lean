import ConvexLarge.TableLog
import ConvexLarge.RateLog

/-! Quantify the three losses in the lower bound. -/
namespace ConvexLarge.Flat
open ConvexGrowth Real

variable {K C k : ℕ}

theorem log_cost (hk : 0 < K) : log ((K:ℝ)+3)-log K ≤ 3/K := by
  have hp : (0:ℝ) < K := by exact_mod_cast hk
  rw [le_div_iff₀ hp,mul_comm]
  linarith [log_step hp (show (0:ℝ) < K+3 by positivity)]

theorem estimate {m s c u z : ℝ} (hm : m=s*(c+2)+1)
    (hs : 1 ≤ s) (hc : 1 ≤ c) (hu : 1 ≤ u)
    (h : s*c*(1+log u)-u*c-s*(1+log c)-m*(1+log u)-4*(c+2) ≤ m*z) :
    -(13*u/s + (4+3*log u+log c)/c) ≤ z := by
  have hu' := log_nonneg hu
  have hc' := log_nonneg hc
  have hs' : 0 < s := by linarith
  have hc'' : 0 < c := by linarith
  have hm' : s*c ≤ m := by linarith
  have hleft := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 13*u/s)
  have hright := mul_le_mul_of_nonneg_right hm'
    (by positivity : 0 ≤ (4+3*log u+log c)/c)
  rw [mul_comm s c,mul_assoc,mul_div_cancel₀ _ hs'.ne'] at hleft
  rw [mul_assoc,mul_div_cancel₀ _ hc''.ne'] at hright
  apply le_of_mul_le_mul_left _ ((mul_pos hs' hc'').trans_le hm')
  rw [hm] at *
  linarith only [h,hleft,hright,mul_le_mul_of_nonneg_right hu hc''.le,
    mul_le_mul_of_nonneg_right hs hu',hs,hc]

theorem log_lower (hK : 0 < K) (hC : 0 < C) (hk : 3 ≤ k)
    (ha : (K+1)*quantum K C ≤ k) :
    -(3/(K:ℝ)+13*K/((2*radius K C k+1:ℕ):ℝ)+(4+3*log K+log C)/C) ≤ log (rate k/k) := by
  let d := radius K C k
  let s := 2*d+1
  let m := times d C
  have hd : K ≤ d := radius_ge ha
  have hd' : 0 < d := hK.trans_le hd
  have hs : K ≤ s := by unfold s; omega
  have hm : 0 < m := times_pos ..
  have hr := lower_rate hd' hK hC hs ((radius_budget hd').trans (by omega)) hk
  have hl := log_lift hm (layer_pos hC hs) hr
  have hu := log_scale hm hk (radius_close K C k)
  have ht := log_tables hK hC hs
  have hh : -(13*(K:ℝ)/s+(4+3*log K+log C)/C) ≤
      log (rate k/k) + (log ((K:ℝ)+3)-log K) := by
    refine estimate (m:=(m:ℝ)) ?_ ?_ ?_ ?_ ?_
    · unfold m times s; push_cast; ring
    · exact_mod_cast (show 1 ≤ s by omega)
    · exact_mod_cast hC
    · exact_mod_cast hK
    rw [log_div (rate_pos hk).ne' (by exact_mod_cast (show k ≠ 0 by omega))]
    change (s:ℝ)*C*(1+log K) - K*C - s*(1+log C) ≤ log (Fintype.card (Layer K C d)) at ht
    linarith only [hl,hu,ht]
  change -(3/(K:ℝ)+13*K/(s:ℝ)+(4+3*log K+log C)/C) ≤ _
  linarith only [hh,log_cost hK]

end ConvexLarge.Flat
