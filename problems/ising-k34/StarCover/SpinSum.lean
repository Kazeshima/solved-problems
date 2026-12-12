import StarCover.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Perform a whole layer of spin sums. The angle at just one star may be
nonzero. All cosh factors are retained, so the resulting identity is
for the original, unnormalized Ising partition function.
-/

namespace StarCover
noncomputable section
open Real

def spin (b : Bool) : ℝ := if b then 1 else -1

theorem spin_cases (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp [spin]

theorem spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

theorem one_sum (u y θ : ℝ) :
    ∑ b : Bool, exp (u*spin b) * cos (y+θ*spin b) =
      (2*cosh u)*(cos y * cos θ - tanh u * sin y * sin θ) := by
  rw [Fintype.sum_bool, Ensemble.mixture,mul_div_cancel₀ _ (mul_pos
    (by norm_num : (0:ℝ) < 2) (cosh_pos u)).ne']
  simp [spin,sub_eq_add_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem layer_sum (u : ι → ℝ) (i : ι) (y θ : ℝ) :
    ∑ b : ι → Bool, (∏ j, exp (u j * spin (b j))) * cos (y + θ * spin (b i)) =
      (∏ j, (2*cosh (u j))) * (cos y*cos θ - tanh (u i)*sin y*sin θ) := by
  let f (j : ι) (b : Bool) := exp (u j * spin b) * if i = j then cos (y+θ*spin b) else 1
  have he (j : ι) : ∑ b, f j b = (2*cosh (u j)) *
      if i = j then cos y*cos θ - tanh (u j)*sin y*sin θ else 1 := by
    by_cases h : i = j
    · simp only [f,h,if_true]
      exact one_sum _ _ _
    simp [f,h,Fintype.sum_bool,spin,cosh_eq]
    ring
  have hid := Fintype.prod_sum (κ := fun _ => Bool) f
  rw [Finset.prod_congr (s₂ := Finset.univ) rfl (fun j _ => he j),
    Finset.prod_mul_distrib,Fintype.prod_ite_eq] at hid
  rw [hid]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [f]
  rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]

end
end StarCover
