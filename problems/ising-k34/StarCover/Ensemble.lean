import StarCover.Triangle
import StarCover.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
Physical finite spin sums in the model remaining after all lifts of
the central site have been summed out. The weights include the induced
triangles and the phase is the sum of all surviving angle-spin products.
No positivity of the real parts of individual configurations is assumed.
-/

namespace StarCover
noncomputable section
open Real

structure Ensemble (α : Type*) where
  w : α → ℝ
  phase : α → ℝ
  i : α → ℝ
  j : α → ℝ
  k : α → ℝ
  pos : ∀ a, 0 < w a
  hi : ∀ a, i a = 1 ∨ i a = -1
  hj : ∀ a, j a = 1 ∨ j a = -1
  hk : ∀ a, k a = 1 ∨ k a = -1

namespace Ensemble
variable {α : Type*} (F : Ensemble α)

def next : Ensemble α := ⟨F.w,F.phase,F.j,F.k,F.i,F.pos,F.hj,F.hk,F.hi⟩

variable [Fintype α]

def Z := ∑ x, F.w x * cos (F.phase x)
def marked (u : α → ℝ) := ∑ x, F.w x * (u x * sin (F.phase x))
def pair (u v : α → ℝ) := ∑ x, F.w x * (u x * v x * cos (F.phase x))
def triple := F.marked (fun x => F.i x * F.j x * F.k x)

def response (u : α → ℝ) := F.marked u / F.Z

def center (p q r : ℝ) :=
  F.response (fun x => tanh (p*F.i x+q*F.j x+r*F.k x))

def data : View :=
  ⟨⟨F.response F.i, - F.pair F.j F.k / F.Z⟩,
   ⟨F.response F.j, - F.pair F.k F.i / F.Z⟩,
   ⟨F.response F.k, - F.pair F.i F.j / F.Z⟩,
   F.triple / F.Z⟩

theorem data_next : F.next.data = F.data.next := by
  have he : F.next.triple = F.triple := by
    unfold triple next marked
    apply Finset.sum_congr rfl
    intro x _
    dsimp
    ring
  unfold data View.next
  rw [he]
  rfl

theorem center_eq {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    F.center p q r =
      cube p q r * F.data.central (edge p q r) (edge q r p) (edge r p q) := by
  have he : F.marked (fun x => tanh (p*F.i x+q*F.j x+r*F.k x)) =
      cube p q r * (ratio (edge p q r)*F.marked F.i + ratio (edge q r p)*F.marked F.j +
        ratio (edge r p q)*F.marked F.k - F.triple) := by
    unfold triple marked
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [conditional_ratio hp hq hr (F.hi x) (F.hj x) (F.hk x)]
    ring
  simp only [center,View.central,data,response,he,div_eq_mul_inv]
  ring

/-- Adding the central angle only at the chosen copy. The factor
cosh times two is already contained in w. -/
def oneAngle (p q r θ : ℝ) :=
  ∑ x, F.w x * (cos (F.phase x)*cos θ -
    tanh (p*F.i x+q*F.j x+r*F.k x)*sin (F.phase x)*sin θ)

theorem oneAngle_eq {p q r θ : ℝ} (hz : 0 < F.Z) :
    F.oneAngle p q r θ = F.Z * (cos θ - F.center p q r * sin θ) := by
  rw [mul_sub,← mul_assoc,center,response,mul_div_cancel₀ _ hz.ne']
  unfold Z marked oneAngle
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Ensemble
end
end StarCover
