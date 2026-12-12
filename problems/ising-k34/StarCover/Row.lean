import StarCover.Blending
import Mathlib.Topology.Order.IntermediateValue

/-!
For the vertex opposite edge jk of the effective triangle, s is the
hyperbolic tangent of its coupling. The ratio b of the linear and
cubic coefficients of the eliminated site's response is (1+s²)/(2s).

The tests here and below are homogeneous. The endpoint of the varying
family has been normalized so that both adjacent pair coefficients are −1.
-/

namespace StarCover
noncomputable section
open Set

def ratio (s : ℝ) := (1 + s^2) / (2*s)

def width (s v : ℝ) := (s + v^2) / (v*(1-s))

def price (s v : ℝ) := (1 + s*v^2) / (v*(1-s))

structure Row (t z : ℝ) (p q r : Port) where
  s : ℝ
  sp : 0 < s
  sl : s < 1
  field : 157/800 ≤ t
  m : ℝ → ℝ
  cont : ContinuousOn m (Icc 0 t)
  floor : ∀ v ∈ Icc 0 t, t ≤ m v
  rays : ∀ v ∈ Ioc 0 t, Test z p q r (v*(1-s)) (m v*(s+v^2))
    (s+v^2) (m v*(v*(1-s))) (1+s*v^2)
  e₀ : ℝ
  n₀ : ℝ
  c₀ : ℝ
  e₀_nn : 0 ≤ e₀
  e₀_le : e₀ ≤ width s t
  n₀_ge : m t ≤ n₀
  c₀_le : c₀ ≤ e₀ + Real.sqrt 32
  small : n₀*e₀ < 2
  first : Test z p q r 1 (n₀*e₀) e₀ n₀ c₀

namespace Row

variable {t z : ℝ} {p q r : Port} (A : Row t z p q r)

abbrev b := ratio A.s
abbrev τ := width A.s t
abbrev ω := A.m t * A.τ

include A in
theorem tp : 0 < t := by linarith only [A.field]

theorem mp {v : ℝ} (hv : v ∈ Icc 0 t) : 0 < A.m v :=
  A.tp.trans_le (A.floor v hv)

theorem atEnd : t ≤ A.m t := A.floor t ⟨A.tp.le,le_rfl⟩

theorem mt : 0 < A.m t := A.tp.trans_le A.atEnd

theorem b_ge : 1 ≤ A.b := by
  have hs := A.sp
  unfold b ratio
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (1-A.s)]

theorem b_pos : 0 < A.b := lt_of_lt_of_le zero_lt_one A.b_ge

theorem τ_pos : 0 < A.τ := by
  have hs := A.sp
  have ht := A.tp
  have hh := sub_pos.mpr A.sl
  unfold τ width
  positivity

theorem ω_pos : 0 < A.ω := mul_pos A.mt A.τ_pos

theorem price_diff : price A.s t - A.τ = (1-t^2)/t := by
  have hs := (sub_pos.mpr A.sl).ne'
  have ht := A.tp.ne'
  unfold price τ width
  field_simp
  ring

theorem price_le : price A.s t ≤ A.τ + Real.sqrt 32 := by
  have hb : (1-t^2)/t ≤ 26/5 := (div_le_iff₀ A.tp).mpr (by nlinarith only [A.field, sq_nonneg t])
  have he : (26/5:ℝ) ≤ Real.sqrt 32 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [A.price_diff, hb, he]

theorem high_price {v : ℝ} (hv : 0 < v) : price A.s v ≤ 2*A.b*width A.s v := by
  have hs := A.sp
  have hh := sub_pos.mpr A.sl
  have hb : 2*A.b = (1+A.s^2)/A.s := by unfold b ratio; field_simp; ring
  rw [hb]
  unfold price width
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [sq_nonneg v, pow_pos hs 3]

end Row
end
end StarCover
