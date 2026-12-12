import SmallCoupling.FirstOrder

/-! A small distortion of the domain changes a variational bound by a factor tending to one. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Filter Topology

def distorted (r c d g : ℝ) := (r + |g| * c)/(1-|g| * d)

theorem distorted_limit (r c d : ℝ) :
    Tendsto (distorted r c d) (𝓝[≠] 0) (𝓝 r) := by
  have t : ContinuousAt (distorted r c d) 0 :=
    (show ContinuousAt (fun g : ℝ => r + |g| * c) 0 from by fun_prop).div
      (show ContinuousAt (fun g : ℝ => 1-|g| * d) 0 from by fun_prop) (by norm_num)
  simpa [distorted] using t.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

omit [CompleteSpace V] [InnerProductSpace ℂ V] in
theorem loss {x y : V} {d g : ℝ} (h : ‖x-y‖ ≤ |g| * d*‖x‖) :
    (1-|g| * d)*‖x‖ ≤ ‖y‖ := by
  have t := norm_add_le (x-y) y
  rw [sub_add_cancel] at t
  linarith

theorem distort {r c d g x y z : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : |g| * d ≤ 1/2)
    (a : (1-|g| * d)*x ≤ y) (b : z ≤ (r + |g| * c)*x) :
    z ≤ distorted r c d g * y := by
  have t : 0 < 1-|g| * d := by linarith
  rw [distorted,div_mul_eq_mul_div,le_div_iff₀ t]
  apply (mul_le_mul_of_nonneg_right b t.le).trans
  rw [mul_assoc,mul_comm x]
  exact mul_le_mul_of_nonneg_left a (by positivity)

end SmallCoupling
