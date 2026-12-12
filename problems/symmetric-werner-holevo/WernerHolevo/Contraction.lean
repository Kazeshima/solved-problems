import WernerHolevo.Bounds

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Quad

variable {N : ℕ} {D : Data} {sys : Fin N → Poly}

namespace Data

theorem affine_dist (hN : N ≤ 128) (hc : Checked D sys) (u v : Fin N → ℝ) (i) :
    |D.affine (sys i) u i - D.affine (sys i) v i| ≤ 128 * (H:ℝ) * dist u v := by
  rw [affine,affine,← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact cube_linear hN (by norm_num [H] : 0 ≤ (H:ℝ)) dist_nonneg _ (u-v)
    (fun j => by exact_mod_cast (hc i).2.2 j) (dist_coord u v)

theorem A_pos : 0 < (A:ℝ) := by norm_num [A]

theorem update_dist (hN : N ≤ 128) (hc : Checked D sys)
    {u v : Fin N → ℝ} (hu : u ∈ Ball N) (hv : v ∈ Ball N) :
    dist (D.update sys u) (D.update sys v) ≤ (1/2:ℝ) * dist u v := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,update,update,← sub_div,abs_div,abs_of_pos A_pos,div_le_iff₀ A_pos,
    sub_sub_sub_comm]
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add (affine_dist hN hc u v i)
    (D.error_dist hN hu hv _ (hc i).1))
  have h : 128 * (H:ℝ) + 64 * (2*M^2) ≤ (1/2:ℝ) * A := by norm_num [M,B,H,A]
  linarith [mul_le_mul_of_nonneg_right h (dist_nonneg : 0 ≤ dist u v)]

theorem eval_zero (p : Poly) : eval (fun _ => (0:ℝ)) p = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih => simp [eval,ih]

theorem update_zero (hc : Checked D sys) :
    dist (D.update sys 0) 0 ≤ (1/2:ℝ) := by
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro i
  have he : |((eval D.point (sys i) : ℤ) : ℝ)| ≤ (F:ℝ) := by
    exact_mod_cast (hc i).2.1
  have h₀ : D.shift (0 : Fin N → ℝ) = fun _ => 0 := by ext; simp [shift]
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,update,error,h₀,eval_zero,
    show D.affine (sys i) (0 : Fin N → ℝ) i = 0 by simp [affine],add_zero,zero_sub,
    abs_div,abs_neg,abs_of_pos A_pos,div_le_iff₀ A_pos]
  exact he.trans (by norm_num [F,A])

theorem update_stable (hN : N ≤ 128) (hc : Checked D sys)
    {u : Fin N → ℝ} (hu : u ∈ Ball N) : D.update sys u ∈ Ball N := by
  apply Metric.mem_closedBall.mpr
  apply le_trans (dist_triangle _ (D.update sys 0) _)
  have he : (0 : Fin N → ℝ) ∈ Ball N := Metric.mem_closedBall_self zero_le_one
  linarith [update_dist hN hc hu he, update_zero hc, Metric.mem_closedBall.mp hu]

end Data

/-- A zero follows from the integer tests alone. Neither a numerical solver nor
    a claim of nonsingularity of the proposed preconditioner is used. -/
theorem valid (hN : N ≤ 128) (hc : Checked D sys) : ExistsSolution sys := by
  let f : Ball N → Ball N := fun u => ⟨D.update sys u.val,Data.update_stable hN hc u.property⟩
  let s : NNReal := ⟨1/2, by norm_num⟩
  have hf : ContractingWith s f := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (1/2:ℝ) < 1
      norm_num
    intro x y
    exact Data.update_dist hN hc x.property y.property
  letI : Nonempty (Ball N) := ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩⟩
  letI : CompleteSpace (Ball N) := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let u := hf.fixedPoint f
  have hu : f u = u := hf.fixedPoint_isFixedPt
  exact ⟨D.assign u.val,Data.solves (congrArg Subtype.val hu)⟩

end Quad

end WernerHolevo
