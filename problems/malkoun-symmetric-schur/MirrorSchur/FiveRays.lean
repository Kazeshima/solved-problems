import MirrorSchur.Approach
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Five rays in dimension four. Rays in each color are orthogonal. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
abbrev F4 := Mat (Fin 4)
abbrev F5 := Mat (Fin 5)
abbrev Frame := Matrix (Fin 4) (Fin 5) ℂ
abbrev Vec5 := Fin 5 → ℂ

def V (c z : ℝ) : Frame :=
  !![1,1,1,0,1; 0,1,c,(c:ℂ)+1,-1; 0,0,1,z,0; 0,0,0,1,1]

def d (c z : ℂ) : Vec5 := ![1,2,c^2+2,(c+1)^2+z^2+1,3]
def w (t : ℂ) : Vec5 := ![1,t,t^2,t^3,t^3]
def wa (t : ℂ) : Vec5 := ![1,0,0,t^3,0]
def wb (t : ℂ) : Vec5 := ![0,t,0,0,t^3]
def we (t : ℂ) : Vec5 := ![0,0,t^2,0,0]

def P (c z : ℝ) (x : Vec5) : F4 := V c z * diagonal x * (V c z)ᴴ

def A (t c z : ℝ) := P c z (wa t)
def B (t c z : ℝ) := P c z (wb t)
def E (t c z : ℝ) := P c z (we t)

theorem p_real (c z : ℝ) {x : Vec5} (h : ∀ i, (x i).im = 0) : isReal (P c z x) := by
  have v (j k) : ((V c z) j k).im = 0 := by
    fin_cases j <;> fin_cases k <;> simp [V]
  intro j k
  unfold P
  rw [Matrix.mul_apply, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def]
  simp [Complex.mul_im, v, h]

theorem real_inputs (t c z : ℝ) : isReal (A t c z) ∧ isReal (B t c z) ∧ isReal (E t c z) := by
  refine ⟨p_real c z ?_,p_real c z ?_,p_real c z ?_⟩ <;> intro i <;>
    fin_cases i <;> simp [wa, wb, we, ← Complex.ofReal_pow]

theorem psd {t : ℝ} (ht : 0 ≤ t) (c z : ℝ) :
    (A t c z).PosSemidef ∧ (B t c z).PosSemidef ∧ (E t c z).PosSemidef := by
  have hp (x : Vec5) (h : ∀ i, 0 ≤ x i) : (P c z x).PosSemidef :=
    (posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same _
  refine ⟨hp _ ?_,hp _ ?_,hp _ ?_⟩ <;> intro i <;>
    fin_cases i <;> simp [wa, wb, we, ← Complex.ofReal_pow, Complex.nonneg_iff] <;> positivity

def clean (c z : ℝ) (x : Vec5) : Prop :=
  ∀ i j, x i * ((V c z)ᴴ * V c z) i j * x j = if i = j then x i * d c z i * x j else 0

theorem clean_a (t : ℂ) (c z : ℝ) : clean c z (wa t) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wa]
  all_goals simp [V, d, Matrix.mul_apply, Fin.sum_univ_four, Complex.star_def]
  all_goals ring_nf
  all_goals simp

theorem clean_b (t : ℂ) (c z : ℝ) : clean c z (wb t) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wb]
  all_goals simp [V, d, Matrix.mul_apply, Fin.sum_univ_four, Complex.star_def]
  all_goals ring_nf
  all_goals simp

theorem clean_e (t : ℂ) (c z : ℝ) : clean c z (we t) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [we]
  all_goals simp [V, d, Matrix.mul_apply, Fin.sum_univ_four, Complex.star_def]
  all_goals ring_nf
  all_goals simp

end Four

end
end MirrorSchur
