import FiniteCoupling.Quartet

/-! A finite threshold follows from a positive quadratic form on the two
components of a vector. No analytic perturbation series is needed. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule
open scoped InnerProductSpace

theorem two_blocks {w b a x y : ℝ} (hw : 0 < w) (hb : a^2 < w*b)
    (hn : 0 < x^2+y^2) : 0 < w*x^2 - 2*a*x*y + b*y^2 := by
  apply pos_of_mul_pos_right _ hw.le
  have he : w * (w*x^2 - 2*a*x*y + b*y^2) = (w*x-a*y)^2 + (w*b-a^2)*y^2 := by ring
  rw [he]
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    rw [hy,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_pow]
    exact mul_pos (sq_pos_of_pos hw) hn
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hy))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem cross_bound {A : Op V} (hs : A.IsSymmetric) {a : ℝ}
    (hn : ∀ x, ‖A x‖ ≤ a * ‖x‖) (x y : V) :
    form A x + form A y - 2*a*‖x‖*‖y‖ ≤ form A (x+y) := by
  have hb : -(a*‖x‖*‖y‖) ≤ Complex.re ⟪A x,y⟫_ℂ :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hn x) (norm_nonneg y))))).1
  have he : Complex.re ⟪A y,x⟫_ℂ = Complex.re ⟪A x,y⟫_ℂ := by
    rw [hs y x,← inner_conj_symm]
    exact Complex.conj_re _
  unfold form
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,
    Complex.add_re,Complex.add_re,Complex.add_re,he]
  linarith

/-- Here B is shifted to have minimum zero. The unshifted free ground
energy, including the term proportional to g², is h. -/
structure Split (q : Op V) where
  A : Op V
  B : Op V
  P : Op V
  h : ℝ
  g : ℝ
  β : ℝ
  a : ℝ
  m : ℝ
  w : ℝ
  hp : 0 < h
  gp : 0 < g
  bp : 0 < β
  wp : 0 < w
  hA : A.IsSymmetric
  positive : ∀ x, 0 ≤ form A x
  norm : ∀ x, ‖A x‖ ≤ a * ‖x‖
  energy : ∀ x, form (ham q) x = h * ‖x‖^2 + g * form B x + form A x
  split : ∀ x, ‖x‖^2 = ‖P x‖^2 + ‖x-P x‖^2
  gap : ∀ x, β * ‖x-P x‖^2 ≤ form B x
  minimum : ∀ x, P x = x → form B x = 0

namespace Split
variable {q D : Op V} (s : Split q)
include s

theorem positive_ham (x : V) (hn : x ≠ 0) : 0 < form (ham q) x := by
  rw [s.energy]
  have hb : 0 ≤ form s.B x :=
    (mul_nonneg s.bp.le (sq_nonneg _)).trans (s.gap x)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos s.hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))) (mul_nonneg s.gp.le hb))
    (s.positive x)

theorem above {x : V} {t : ℝ} (hn : x ≠ 0)
    (hcut : s.a^2 < s.w*(s.g*s.β-t))
    (hmin : (t+s.w)*‖s.P x‖^2 ≤ form s.A (s.P x)) :
    (s.h+t)*‖x‖^2 < form (ham q) x := by
  have he := s.split x
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  rw [he] at hp
  have hq := two_blocks s.wp hcut hp
  have hxy := cross_bound s.hA s.norm (s.P x) (x-s.P x)
  rw [add_sub_cancel] at hxy
  have hb := mul_le_mul_of_nonneg_left (s.gap x) s.gp.le
  rw [s.energy,he]
  linarith [s.positive (x-s.P x)]

theorem count (sym : Symmetry q D) {p : V →ₗ[ℂ] W} (hw : finrank ℂ W ≤ 4)
    (hneg : ∀ x, D x = -x → p x = 0)
    (hcut : s.a^2 < s.w * (s.g*s.β-s.m))
    (hmin : ∀ x, p x = 0 → (s.m+s.w)*‖s.P x‖^2 ≤ form s.A (s.P x))
    {z : V} (hn : z ≠ 0) (hd : D z = 0) (hz : s.P z = z)
    (htrial : form s.A z = s.m * ‖z‖^2) :
    ∃ E, 0 < E ∧ E ≤ s.h+s.m ∧ Ground q E 4 := by
  have h : Window (ham q) (s.h+s.m) p :=
    ⟨hw,fun x hx hp => s.above hx hcut (hmin x hp)⟩
  apply sym.quartet h s.positive_ham hneg hn hd
  rw [s.energy,s.minimum z hz,htrial]
  linarith

end Split
end FiniteCoupling
