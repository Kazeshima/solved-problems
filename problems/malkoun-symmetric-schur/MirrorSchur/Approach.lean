import MirrorSchur.Join
import Mathlib.Analysis.SpecificLimits.Basic

/-! Determinant ratios are multiplicative and their limiting values can be concatenated. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def isReal (M : Mat (Fin n)) := ∀ i j, (M i j).im = 0

theorem real_zero : isReal (0 : Mat (Fin n)) := by intro i j; simp

theorem real_join {X : Mat (Fin m)} {Y : Mat (Fin n)} (x : isReal X) (y : isReal Y) :
    isReal (join X Y) := by
  intro i j
  unfold join
  rw [submatrix_apply]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  cases u <;> cases v <;> simp [x _ _, y _ _]

def valid (A B D : Mat (Fin n)) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ D.PosSemidef ∧ 0 < (L A B D).det.re ∧
  isReal A ∧ isReal B ∧ isReal D

def ratio (A B D : Mat (Fin n)) : ℝ := (R A B D).det.re / (L A B D).det.re

def approaches (n : ℕ) (x : ℝ) : Prop :=
  ∃ A B D : ℝ → Mat (Fin n),
    (∀ᶠ t : ℝ in 𝓝[>] 0, valid (A t) (B t) (D t)) ∧
    Tendsto (fun t => ratio (A t) (B t) (D t)) (𝓝[>] 0) (𝓝 x)

variable {A B D : Mat (Fin m)} {E F H : Mat (Fin n)}

theorem det_real_mul {X : Mat (Fin m)} (h : X.IsHermitian) (z : ℂ) :
    (X.det * z).re = X.det.re * z.re := by
  have p : star X.det = X.det := by rw [← det_conjTranspose, h.eq]
  have u := congrArg Complex.im p
  rw [Complex.star_def, Complex.conj_im] at u
  rw [Complex.mul_re, show X.det.im = 0 by linarith, zero_mul, sub_zero]

theorem valid_join (h : valid A B D) (g : valid E F H) :
    valid (join A E) (join B F) (join D H) := by
  refine ⟨join_psd h.1 g.1, join_psd h.2.1 g.2.1, join_psd h.2.2.1 g.2.2.1, ?_,
    real_join h.2.2.2.2.1 g.2.2.2.2.1, real_join h.2.2.2.2.2.1 g.2.2.2.2.2.1,
    real_join h.2.2.2.2.2.2 g.2.2.2.2.2.2⟩
  rw [join_L, det_join, det_real_mul (l_psd h.1 h.2.1 h.2.2.1).1]
  exact mul_pos h.2.2.2.1 g.2.2.2.1

theorem ratio_join (h : valid A B D) (E F H : Mat (Fin n)) :
    ratio (join A E) (join B F) (join D H) = ratio A B D * ratio E F H := by
  simp only [ratio, join_L, join_R, det_join, det_real_mul (l_psd h.1 h.2.1 h.2.2.1).1,
    det_real_mul (r_herm h.1.1 h.2.1.1 h.2.2.1.1), div_mul_div_comm]

theorem approaches.mul {x y : ℝ} (hx : approaches m x) (hy : approaches n y) :
    approaches (m+n) (x*y) := by
  obtain ⟨a,b,d,h,f⟩ := hx
  obtain ⟨e,g,u,p,v⟩ := hy
  refine ⟨fun t => join (a t) (e t), fun t => join (b t) (g t), fun t => join (d t) (u t),
    ?_, (f.mul v).congr' ?_⟩
  · filter_upwards [h,p] with t ht pt using valid_join ht pt
  filter_upwards [h] with t ht using (ratio_join ht _ _ _).symm

end
end MirrorSchur
