import StarCover.Row
import Mathlib.Tactic.GCongr

/-!
A uniform endpoint estimate. The homogeneous certificate uses
a = 26s − 1 and b = 26(1−s). They are nonnegative on [1/26,1].
-/

namespace StarCover
noncomputable section

theorem poly_base {s : ℝ} (h : 1/26 ≤ s) (h' : s ≤ 1) :
    (1-s^2)^2*(s-1/26)^2 ≤ 8*(1/26)*s*(1+s^2)*(s+1/26)*(2-s+1/26) := by
  let a := 26*s - 1
  let b := 26*(1-s)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  let C := 63264*b^6 + 2272784*a*b^5 + 74335*a^2*b^4 + 5897280*a^3*b^3 +
    148180960*a^4*b^2 + 43795584*a^5*b + 205006464*a^6 +
    22000000*a*b*(b^2-6*a^2)^2 + 500000*b^2*(b^2-4*a^2)^2
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have he : C = 75418890625000000 *
      (8*(1/26)*s*(1+s^2)*(s+1/26)*(2-s+1/26) - (1-s^2)^2*(s-1/26)^2) := by
    dsimp [C,a,b]
    ring
  rw [he] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by norm_num))

theorem poly_bound {s x : ℝ} (hl : 1/26 ≤ x) (h : x ≤ s) (h' : s ≤ 1) :
    (1-s^2)^2*(s-x)^2 ≤ 8*x*s*(1+s^2)*(s+x)*(2-s+x) := by
  have hs : 0 < s := by linarith
  have hx : 0 < x := by linarith
  have h2 : 0 < 2-s := by linarith
  calc
    _ ≤ (1-s^2)^2*(s-1/26)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2)
        (sq_nonneg _)
    _ ≤ _ := poly_base (hl.trans h) h'
    _ ≤ _ := by gcongr

theorem endpoint_quad {s t m : ℝ} (ht : 157/800 ≤ t) (hm : t ≤ m)
    (hl : t^2 ≤ s) (h' : s ≤ 1) :
    (1-s^2)^2*(s-t^2)^2 ≤
      8*s*(1+s^2)*(s+t^2)*(m^2*(s+t^2) + 2*m*t*(1-s)) := by
  have hx : 1/26 ≤ t^2 := by nlinarith
  have hs : 0 < s := by linarith
  have tp : 0 < t := by linarith
  have hh : t^2*(2-s+t^2) ≤ m^2*(s+t^2) + 2*m*t*(1-s) := by
    have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tp.le hm 2)
      (show 0 ≤ s+t^2 by positivity)
    linarith only [hg, mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) tp.le) (sub_nonneg.mpr h')]
  linarith only [poly_bound hx hl h',
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*s*(1+s^2)*(s+t^2) by positivity)]

end
end StarCover
