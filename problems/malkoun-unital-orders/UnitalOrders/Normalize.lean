import UnitalOrders.Weighted

/-! # A positive definite sum commuting with the three inputs -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
def Dominates (L R : Mat ι) :=
  ∃ l : L.PosDef, ∃ r : R.PosDef, Supports l.1.eigenvalues r.1.eigenvalues

theorem CentralData.dominates (g : CentralData A B C K) :
    Dominates (K * lhs A B C) (K * rhs A B C) := by
  refine ⟨g.left,g.right,?_⟩
  intro w hw
  let V := g.left.1.eigenvectorUnitary
  have u : rotate V (K * lhs A B C) = diagR g.left.1.eigenvalues :=
    g.left.1.star_mul_self_mul_eq_diagonal
  rw [rotate_mul,left_rotate] at u
  have s := (g.basis V).support g.left.eigenvalues_pos u hw
  rw [← right_rotate,← rotate_mul] at s
  simp only [mix_rotated g.right.1] at s
  obtain ⟨σ,hσ⟩ := pick_perm (mix_stochastic (star V * g.right.1.eigenvectorUnitary))
    g.right.1.eigenvalues w
  exact ⟨σ,hσ.trans s⟩

theorem scale_cubics (e : A+B+C = 1) (u : Commute S A) (v : Commute S B) (w : Commute S C) :
    lhs (S*A) (S*B) (S*C) = S^3 * lhs A B C ∧
    rhs (S*A) (S*B) (S*C) = S^3 * rhs A B C := by
  have h : sumM (S*A) (S*B) (S*C) = S := by rw [sumM,← mul_add,← mul_add,e,mul_one]
  have z : sumM A B C = 1 := e
  constructor
  · simp only [lhs,cubes,h,z,one_pow,mul_one,mul_smul_comm,mul_add,
      u.mul_pow,v.mul_pow,w.mul_pow]
  · simp only [rhs,prodM,squares,h,z,one_mul,mul_smul_comm,mul_add,u.mul_pow,v.mul_pow,
      w.mul_pow,← mul_assoc,show S*S^2 = S^3 from (pow_succ' S 2).symm]

structure Central (A B C : Mat ι) : Prop where
  a : A.PosSemidef
  b : B.PosSemidef
  c : C.PosSemidef
  u : Commute (sumM A B C) A
  v : Commute (sumM A B C) B
  w : Commute (sumM A B C) C

theorem normalize (h : Central A B C) (d : (sumM A B C).PosDef) :
    Dominates (lhs A B C) (rhs A B C) := by
  let S := sumM A B C
  have l : S⁻¹*S = 1 := nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp d.isUnit)
  have r : S*S⁻¹ = 1 := mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp d.isUnit)
  have ss : Commute S S⁻¹ := r.trans l.symm
  have e : S⁻¹*A + S⁻¹*B + S⁻¹*C = 1 := by rw [← mul_add,← mul_add]; exact l
  have u := ss.mul_right h.u
  have v := ss.mul_right h.v
  have w := ss.mul_right h.w
  have g : CentralData (S⁻¹*A) (S⁻¹*B) (S⁻¹*C) (S^3) :=
    ⟨psd_prod d.inv.posSemidef h.a (inv_commute d h.u),
      psd_prod d.inv.posSemidef h.b (inv_commute d h.v),
      psd_prod d.inv.posSemidef h.c (inv_commute d h.w),e,
      pd_of_unit (d.posSemidef.pow 3) (d.isUnit.pow 3),u.pow_left 3,v.pow_left 3,w.pow_left 3⟩
  have z := g.dominates
  obtain ⟨e1,e2⟩ := scale_cubics e u v w
  rw [← e1,← e2] at z
  simpa only [← mul_assoc,r,one_mul] using z

end
end UnitalOrders
