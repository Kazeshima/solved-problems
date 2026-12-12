import FiniteCoupling.Bernstein

/-! A homogeneous form of the degree-four Bernstein test, allowing
arbitrary subintervals specified by integer numerators a < b and a
positive common denominator d. -/

noncomputable section
namespace FiniteCoupling.Certificate

def first (p q r u v a d : ℝ) :=
  12*(d^4*p + a*d^3*q + a^2*d^2*r + a^3*d*u + a^4*v)

def next (p q r u v a b d : ℝ) :=
  3*(4*d^4*p + (3*a+b)*d^3*q + 2*a*(a+b)*d^2*r +
      a^2*(a+3*b)*d*u + 4*a^3*b*v)

def middle (p q r u v a b d : ℝ) :=
  2*(6*d^4*p + 3*(a+b)*d^3*q + (a^2+4*a*b+b^2)*d^2*r +
      3*a*b*(a+b)*d*u + 6*a^2*b^2*v)

theorem weighted (p q r u v a b d s t : ℝ) :
    s^4*first p q r u v a d + 4*s^3*t*next p q r u v a b d +
    6*s^2*t^2*middle p q r u v a b d + 4*s*t^3*next p q r u v b a d +
    t^4*first p q r u v b d =
    12*((d*(s+t))^4*p + (d*(s+t))^3*(a*s+b*t)*q +
       (d*(s+t))^2*(a*s+b*t)^2*r + d*(s+t)*(a*s+b*t)^3*u + (a*s+b*t)^4*v) := by
  unfold first next middle
  ring

theorem subinterval {p q r u v a b d g : ℝ} (hd : 0 < d) (hab : a < b)
    (hl : a ≤ d*g) (hr : d*g ≤ b)
    (h₀ : 0 < first p q r u v a d) (h₁ : 0 < next p q r u v a b d)
    (h₂ : 0 < middle p q r u v a b d) (h₃ : 0 < next p q r u v b a d)
    (h₄ : 0 < first p q r u v b d) :
    0 < p + q*g + r*g^2 + u*g^3 + v*g^4 := by
  let s := (b-d*g)/(b-a)
  let t := (d*g-a)/(b-a)
  have hc : 0 < b-a := sub_pos.mpr hab
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hr) hc.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hc.le
  have he : s+t = 1 := by unfold s t; field_simp
  have hx : a*s+b*t = d*g := by unfold s t; field_simp; ring
  have e := weighted p q r u v a b d s t
  rw [he,mul_one,hx] at e
  have hh : 0 < s^4*first p q r u v a d + 4*s^3*t*next p q r u v a b d +
      6*s^2*t^2*middle p q r u v a b d + 4*s*t^3*next p q r u v b a d +
      t^4*first p q r u v b d := by
    rcases ht.eq_or_lt with h|h
    · have h' : s = 1 := by linarith
      simpa [← h,h'] using h₀
    · positivity
  rw [e] at hh
  apply pos_of_mul_pos_right _ (show 0 ≤ 12*d^4 by positivity)
  linarith only [hh]

theorem rotated_four {g : ℝ} (hg : 0 < g) (ht : 6*g ≤ 1) :
    -120*g^4 + 768*g^6 - 592*g^8 < 0 := by
  have h : 0 < 120 - 768*g^2 + 592*g^4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-6*g by linarith) hg.le,sq_nonneg (g^2)]
  linarith only [mul_pos (show 0 < g^4 by positivity) h]

theorem rotated_five {g : ℝ} (hg : 0 < g) (ht : 6*g ≤ 1) :
    -8*g^4 + 155*g^6 - 70*g^8 < 0 := by
  have h : 0 < 8 - 155*g^2 + 70*g^4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-6*g by linarith) hg.le,sq_nonneg (g^2)]
  linarith only [mul_pos (show 0 < g^4 by positivity) h]

end FiniteCoupling.Certificate
