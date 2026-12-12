import StarCover.Ensemble

/-!
Angle reductions by arctan v and arctan w, and an optional edge
deletion represented by 1−s σⱼ σₖ. The common positive factor cos φ cos ψ
is retained throughout.
-/

namespace StarCover
noncomputable section
open Real

def norm (v w : ℝ) := cos (arctan v) * cos (arctan w)
def constPart (s v w : ℝ) := 1+s*v*w
def leftPart (s v w : ℝ) := v-s*w
def rightPart (s v w : ℝ) := w-s*v
def pairPart (s v w : ℝ) := s+v*w

theorem norm_pos (v w : ℝ) : 0 < norm v w := mul_pos
  (cos_pos_of_mem_Ioo (arctan_mem_Ioo v)) (cos_pos_of_mem_Ioo (arctan_mem_Ioo w))

theorem cos_spin {j : ℝ} (hj : j = 1 ∨ j = -1) (v : ℝ) :
    cos (arctan v*j) = cos (arctan v) := by
  rcases hj with rfl|rfl <;> simp

theorem sin_spin {j : ℝ} (hj : j = 1 ∨ j = -1) (v : ℝ) :
    sin (arctan v*j) = cos (arctan v) * (v*j) := by
  have he := tan_arctan v
  rw [tan_eq_sin_div_cos,div_eq_iff (cos_pos_of_mem_Ioo (arctan_mem_Ioo v)).ne'] at he
  rcases hj with rfl|rfl <;> simp [he,mul_comm]

theorem real_factor {j k : ℝ} (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1)
    (s v w : ℝ) :
    (1-s*j*k)*cos (arctan v*j+arctan w*k) =
      norm v w * (constPart s v w - pairPart s v w*j*k) := by
  rw [cos_add, cos_spin hj, cos_spin hk, sin_spin hj, sin_spin hk]
  unfold norm constPart pairPart
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> ring

theorem imag_factor {j k : ℝ} (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1)
    (s v w : ℝ) :
    (1-s*j*k)*sin (arctan v*j+arctan w*k) =
      norm v w * (leftPart s v w*j + rightPart s v w*k) := by
  rw [sin_add, cos_spin hj, cos_spin hk, sin_spin hj, sin_spin hk]
  unfold norm leftPart rightPart
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> ring

namespace Ensemble
variable {α : Type*} (F : Ensemble α)

def arg (v w : ℝ) (x : α) := F.phase x - (arctan v * F.j x + arctan w * F.k x)
def factor (s : ℝ) (x : α) := 1-s*F.j x*F.k x

variable [Fintype α]

def tiltedZ (s v w : ℝ) :=
  ∑ x, F.w x * (F.factor s x * cos (F.arg v w x))

def tiltedD (s v w : ℝ) :=
  ∑ x, F.w x * (F.i x * (F.factor s x * sin (F.arg v w x)))

def tilted (s v w : ℝ) := F.tiltedD s v w / F.tiltedZ s v w

theorem tiltedZ_raw (s v w : ℝ) :
    F.tiltedZ s v w = norm v w * (constPart s v w * F.Z +
      leftPart s v w * F.marked F.j + rightPart s v w * F.marked F.k -
      pairPart s v w * F.pair F.j F.k) := by
  unfold tiltedZ Z marked pair
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold factor arg
  rw [cos_sub,mul_add,mul_left_comm _ (cos (F.phase x)),
    mul_left_comm _ (sin (F.phase x)),real_factor (F.hj x) (F.hk x),
    imag_factor (F.hj x) (F.hk x)]
  ring

theorem tiltedD_raw (s v w : ℝ) :
    F.tiltedD s v w = norm v w * (constPart s v w * F.marked F.i -
      leftPart s v w * F.pair F.i F.j - rightPart s v w * F.pair F.k F.i -
      pairPart s v w * F.triple) := by
  unfold tiltedD triple marked pair
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold factor arg
  rw [sin_sub,mul_sub,mul_left_comm _ (sin (F.phase x)),
    mul_left_comm _ (cos (F.phase x)),real_factor (F.hj x) (F.hk x),
    imag_factor (F.hj x) (F.hk x)]
  ring

end Ensemble
end
end StarCover
