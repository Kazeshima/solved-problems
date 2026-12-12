import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical bookkeeping for the potential estimate. N is the number
of ordinary loads plus one, d is the square of the lower sample-space
size D and a is the exponential parameter.
-/

namespace StateMaximum.Allocation

theorem drift_algebra {N d a u p q r v s C : ℝ} (hN : 1 ≤ N) (hd : 0 < d)
    (hdN : d ≤ N^2) (hclose : N^2 - d ≤ a*N^2)
    (ha : 0 ≤ a) (hb : a ≤ 1/1000) (hu : 0 ≤ u) (hs : N*u = a)
    (hp : 0 ≤ p) (hq : q ≤ 3*p) (hv : v ≤ p) (hC : 0 ≤ C)
    (hpair : d*s ≤ N*v - (3/20)*N*p + 2*N^2*C)
    (hstep : r - q ≤ -(u*v) + 5*u^2*p + a*s) :
    N*(r-q) ≤ -(a*q)/24 + 4*a*N*C := by
  have hn : 0 ≤ N := by linarith
  have hx : N*u^2 ≤ a^2 := by
    have hu' : u ≤ a := by nlinarith
    rw [sq u,← mul_assoc,hs,sq a]
    exact mul_le_mul_of_nonneg_left hu' ha
  have step : N*(r-q) ≤ -(a*v) + 5*a^2*p + a*N*s := by
    have he : N*u*v = a*v := by rw [hs]
    linarith only [mul_le_mul_of_nonneg_left hstep hn,mul_le_mul_of_nonneg_right hx hp,he]
  have c1 : a*(N^2-d)*v ≤ a^2*N^2*p := by
    have h1 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hdN)
    have h2 := mul_le_mul_of_nonneg_right hclose hp
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) ha]
  have c2 := mul_le_mul_of_nonneg_left hdN (mul_nonneg (sq_nonneg a) hp)
  have c3 : 6*a^2*N^2*p + a*N^2*p/8 ≤ (3/20)*a*N^2*p := by
    have hm : 6*a + 1/8 ≤ 3/20 := by linarith
    have hn' := mul_nonneg (mul_nonneg ha (sq_nonneg N)) hp
    linarith only [mul_le_mul_of_nonneg_right hm hn']
  have c4 : a*d*q/24 ≤ a*N^2*p/8 := by
    have hm := mul_le_mul_of_nonneg_left hq (mul_nonneg ha hd.le)
    have hn' := mul_le_mul_of_nonneg_left hdN (mul_nonneg ha hp)
    linarith only [hm,hn']
  have c5 : 2*a*N^3*C ≤ 4*a*d*N*C := by
    have hm : N^2 ≤ 2*d := by
      linarith only [hclose,mul_le_mul_of_nonneg_right hb (sq_nonneg N),hd]
    linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg ha hn) hC)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left step hd.le,
    mul_le_mul_of_nonneg_left hpair (mul_nonneg ha hn),c1,c2,c3,c4,c5]

theorem drift_bootstrap {N a p q C : ℝ} (hN : 1 ≤ N) (hb : a ≤ 1/1000)
    (hp : p ≤ 96*N*C) (hs : N*(q-p) ≤ -(a*p)/24 + 4*a*N*C) :
    q ≤ 96*N*C := by
  have hv := mul_le_mul_of_nonneg_left hp (show 0 ≤ N - a/24 by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < N by linarith)
  linarith only [hv,hs]

end StateMaximum.Allocation
