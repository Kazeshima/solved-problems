import ConvexPatterns.Slope

/-! A central slope is bounded by the typical average over a one-sided
window, plus the total acceleration allowed over that window. -/
namespace ConvexPatterns
open LocalConvex List

variable {p : List ℕ} {a b k n i j m c : ℕ}

theorem coarse_slope (hp : IsPerm k n p) (hi : i+1 < n) :
    -(n:ℤ) ≤ slope p i ∧ slope p i ≤ n := by
  have := entry_lt hp hi
  have := entry_lt hp (show i < n by omega)
  unfold slope
  omega

theorem upper_slope (hp : IsPerm k n p) (h : m ≤ i) (hi : i+1 < n)
    (hb : n ≤ (m+1)*b) : slope p i ≤ (b:ℤ) + k*m := by
  have hs := (slope_interval p (i-m) (m+1) (slope p i-k*m) n (by
    intro j hj hj'
    have hji : j ≤ i := by omega
    refine ⟨?_,(coarse_slope hp (by omega)).2⟩
    have := slope_guard hp hji hi
    have : (i:ℤ)-j ≤ m := by omega
    nlinarith)).1
  have hh := entry_lt hp (show i-m+(m+1)<n by omega)
  have hc : (n:ℤ) ≤ ((m:ℤ)+1)*b := by exact_mod_cast hb
  push_cast at hs
  by_contra! h'
  nlinarith [mul_pos (by omega : (0:ℤ) < m+1) (sub_pos.mpr h')]

theorem lower_slope (hp : IsPerm k n p) (hi : i+(m+1) < n)
    (hb : n ≤ (m+1)*b) : -((b:ℤ) + k*m) ≤ slope p i := by
  have hs := (slope_interval p i (m+1) (-(n:ℤ)) (slope p i+k*m) (by
    intro j hj hj'
    refine ⟨(coarse_slope hp (by omega)).1,?_⟩
    have := slope_guard hp hj (by omega)
    have : (j:ℤ)-i ≤ m := by omega
    nlinarith)).2
  have hh := entry_lt hp (show i<n by omega)
  have hc : (n:ℤ) ≤ ((m:ℤ)+1)*b := by exact_mod_cast hb
  push_cast at hs
  by_contra! h'
  nlinarith [mul_pos (by omega : (0:ℤ) < m+1) (sub_pos.mpr h')]

end ConvexPatterns
