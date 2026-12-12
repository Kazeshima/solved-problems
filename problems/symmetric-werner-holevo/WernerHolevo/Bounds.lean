import WernerHolevo.Expansion

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Quad

variable {N : ℕ}

def M : ℝ := 128 * (B : ℝ)

theorem M_pos : 0 ≤ M := by norm_num [M,B]

theorem eval_diff (p : Poly) {x y : ℕ → ℝ} {d : ℝ}
    (hx : ∀ k, |x k| ≤ M) (hy : ∀ k, |y k| ≤ M)
    (hd : ∀ k, |x k - y k| ≤ M*d) :
    |eval x p - eval y p| ≤ (p.length:ℝ) * (2*M^2*d) := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    have h₁ := mul_le_mul (hd m.x) (hx m.y) (abs_nonneg _) ((abs_nonneg _).trans (hd m.x))
    have h₂ := mul_le_mul (hd m.y) (hy m.x) (abs_nonneg _) ((abs_nonneg _).trans (hd m.y))
    rw [← abs_mul] at h₁ h₂
    have hm : |x m.x*x m.y-y m.x*y m.y| ≤ 2*M^2*d := by
      rw [show x m.x*x m.y-y m.x*y m.y =
        (x m.x-y m.x)*x m.y + (x m.y-y m.y)*y m.x by ring]
      exact le_trans (abs_add_le _ _) (by linarith)
    simp only [eval,List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_add_comm]
    refine le_trans (abs_add_le _ _) ?_
    split
    · rw [neg_sub_neg,abs_sub_comm (y m.x * y m.y)]
      linarith
    linarith

theorem cube_linear {b d : ℝ} (hN : N ≤ 128) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (a u : Fin N → ℝ) (ha : ∀ j, |a j| ≤ b) (hu : ∀ j, |u j| ≤ d) :
    |∑ j, a j*u j| ≤ 128*b*d := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (j : Fin N) (_ : j ∈ univ) : |a j*u j| ≤ b*d := by
    rw [abs_mul]
    exact mul_le_mul (ha _) (hu _) (abs_nonneg _) hb
  apply le_trans (sum_le_card_nsmul _ _ _ he)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hb) hd

abbrev Ball (N : ℕ) := Metric.closedBall (0 : Fin N → ℝ) 1

theorem bound {u : Fin N → ℝ} (hu : u ∈ Ball N) (j : Fin N) : |u j| ≤ 1 := by
  have ht := (dist_pi_le_iff zero_le_one).mp (Metric.mem_closedBall.mp hu) j
  simpa [Real.dist_eq] using ht

theorem dist_coord (u v : Fin N → ℝ) (j : Fin N) : |u j - v j| ≤ dist u v := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist u v j

namespace Data

variable (D : Data)

theorem shift_bound (hN : N ≤ 128) {u : Fin N → ℝ} (hu : u ∈ Ball N) (k) :
    |D.shift u k| ≤ M := by
  have hb : ∀ j : Fin N, |(D.step j.val k : ℝ)| ≤ (B:ℝ) :=
    fun j => by exact_mod_cast D.step_bound j.val k
  simpa only [shift,M,mul_one] using cube_linear hN (by norm_num [B] : 0 ≤ (B:ℝ))
    zero_le_one _ u hb (bound hu)

theorem shift_sub (u v : Fin N → ℝ) (k) : D.shift u k - D.shift v k = D.shift (u-v) k := by
  simp [shift,mul_sub,sum_sub_distrib]

theorem shift_dist (hN : N ≤ 128) (u v : Fin N → ℝ) (k) :
    |D.shift u k - D.shift v k| ≤ M * dist u v := by
  rw [D.shift_sub]
  exact cube_linear hN (by norm_num [B] : 0 ≤ (B:ℝ)) dist_nonneg _ (u-v)
    (fun j => by exact_mod_cast D.step_bound j.val k) (dist_coord u v)

theorem error_dist (hN : N ≤ 128) {u v : Fin N → ℝ} (hu : u ∈ Ball N)
    (hv : v ∈ Ball N) (p : Poly) (hp : p.length ≤ 64) :
    |D.error p u - D.error p v| ≤ 64 * (2*M^2*dist u v) := by
  rw [error,error,add_sub_add_left_eq_sub]
  exact le_trans (eval_diff _ (D.shift_bound hN hu) (D.shift_bound hN hv) (D.shift_dist hN u v))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity))

end Data
end Quad

end WernerHolevo
