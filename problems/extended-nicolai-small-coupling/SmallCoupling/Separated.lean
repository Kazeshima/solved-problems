import SmallCoupling.Scalar
import Mathlib.Data.Real.Sqrt

/-! A unit complex phase separating a growing root from the remaining terms. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule


namespace Data

def zed : ℂ := ⟨1/3, 2 * Real.sqrt 2 / 3⟩
def alpha : ℂ := ⟨-4/3, 4 * Real.sqrt 2 / 3⟩
def beta : ℂ := ⟨2/3, -2 * Real.sqrt 2 / 3⟩

theorem zed_unit : ‖zed‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp only [zed]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem norm_alpha : ‖alpha‖ = 4/Real.sqrt 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 4/Real.sqrt 3)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  dsimp only [alpha]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem norm_beta : ‖beta‖ = 2/Real.sqrt 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2/Real.sqrt 3)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  dsimp only [beta]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem roots_sum : alpha + beta = zed - 1 := by
  apply Complex.ext <;> simp [alpha,beta,zed] <;> ring

theorem roots_prod : alpha * beta = (1 + zed)^2 := by
  apply Complex.ext <;> simp [alpha,beta,zed,pow_two] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem main_formula (n : ℕ) :
    mainTerm zed (state zed n) = alpha^(n+1) + beta^(n+1) := by
  match n with
  | 0 => rw [state,pow_one,pow_one,roots_sum]; simp [init,mainTerm]
  | 1 =>
    have e : mainTerm zed (state zed 1) = (zed-1)^2 - 2*(1+zed)^2 := by
      simp only [mainTerm,state,next,init]
      ring
    rw [e, ← roots_sum, ← roots_prod]
    ring
  | n+2 =>
    rw [state,state,quadratic_step,← state,main_formula (n+1),main_formula n,
      ← roots_sum, ← roots_prod]
    ring

theorem err_estimate {z : ℂ} (h : ‖z‖ = 1) (n : ℕ) :
    ‖error z (state z n)‖ ≤ 2^(n+1) := by
  have t : ‖1-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [h,norm_one]; norm_num)
  match n with
  | 0 => rw [state,error0,pow_one]; exact t
  | 1 => rw [state,state,error1,norm_mul,h]; norm_num
  | 2 =>
    rw [state,state,state,error2,norm_mul,norm_mul,h,norm_sub_rev]
    norm_num
    linarith
  | n+3 =>
    rw [state,state,state,cubic_step,← state]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_mul,h,norm_neg]
    norm_num only [Complex.norm_ofNat,mul_one,one_mul]
    have x := mul_le_mul_of_nonneg_left (err_estimate h (n+1)) (by norm_num : (0:ℝ) ≤ 3)
    have y := mul_le_mul t (err_estimate h n) (norm_nonneg _) (by norm_num)
    exact (add_le_add x y).trans_eq (by ring)

theorem signed_lower (n : ℕ) :
    (4/Real.sqrt 3)^(n+1) - (2/Real.sqrt 3)^(n+1) - 2^(n+1) ≤
      ‖close zed (state zed n)‖ := by
  have e := err_estimate zed_unit n
  let c := close zed (state zed n)
  let d := error zed (state zed n)
  have f : alpha^(n+1) = c - d - beta^(n+1) := by
    unfold c d error
    rw [main_formula]
    ring
  have b := (norm_sub_le (c-d) (beta^(n+1))).trans
    (add_le_add_right (norm_sub_le c d) _)
  rw [← f,norm_pow,norm_pow,norm_alpha,norm_beta] at b
  change ‖d‖ ≤ _ at e
  change _ ≤ ‖c‖
  linarith

end Data
end SmallCoupling.Graded
