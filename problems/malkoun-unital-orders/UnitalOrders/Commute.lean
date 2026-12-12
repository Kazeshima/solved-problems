import UnitalOrders.Unital

/-! # Commuting positive products and diagonal functional calculus -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
theorem diag_commute {p x : ι → ℝ} (h : Commute (diagR p) S)
    (hx : ∀ i j, p i = p j → x i = x j) : Commute (diagR x) S := by
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Mat ι => M i j) h.eq
  simp only [diagR,diagonal_mul,mul_diagonal] at e ⊢
  by_cases z : S i j = 0
  · rw [z,mul_zero,zero_mul]
  have u : (p i : ℂ) = (p j : ℂ) := mul_right_cancel₀ z (e.trans (mul_comm _ _))
  rw [hx i j (Complex.ofReal_injective u),mul_comm]

theorem commute_basis (V : Uni ι) :
    Commute (rotate V A) (rotate V B) ↔ Commute A B := by
  have pull (M : Mat ι) : (V : Mat ι) * rotate V M * star (V : Mat ι) = M := by
    have vv : (V : Mat ι) * star (V : Mat ι) = 1 := V.2.2
    rw [rotate,← mul_assoc,← mul_assoc,vv,one_mul,mul_assoc,
      vv,mul_one]
  constructor
  · intro h
    have e := h.eq
    rw [← rotate_mul,← rotate_mul] at e
    simpa only [pull] using congrArg (fun M => (V : Mat ι) * M * star (V : Mat ι)) e
  · intro h
    exact show rotate V A * rotate V B = rotate V B * rotate V A by
      rw [← rotate_mul,← rotate_mul,h.eq]

theorem commute_root (h : K.PosSemidef) (u : Commute (K^2) S) : Commute K S := by
  let V := h.1.eigenvectorUnitary
  let f := h.1.eigenvalues
  have z : rotate V K = diagR f := h.1.star_mul_self_mul_eq_diagonal
  have t := (commute_basis V).mpr u
  rw [rotate_power,z,sq,diagR_mul] at t
  rw [← commute_basis V,z]
  apply diag_commute t
  intro i j e
  have vi : 0 ≤ f i := h.eigenvalues_nonneg _
  have vj : 0 ≤ f j := h.eigenvalues_nonneg _
  change f i * f i = f j * f j at e
  nlinarith only [vi,vj,e]

theorem commute_sqrt (h : K.PosSemidef) (u : Commute K S) : Commute h.sqrt S :=
  commute_root h.posSemidef_sqrt (by rw [h.sq_sqrt]; exact u)

omit [DecidableEq ι] in
theorem herm_prod (a : A.IsHermitian) (b : B.IsHermitian) (h : Commute A B) :
    (A*B).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,a.eq,b.eq,h.eq]

theorem psd_prod (a : A.PosSemidef) (b : B.PosSemidef) (h : Commute A B) :
    (A*B).PosSemidef := by
  have v := b.conjTranspose_mul_mul_same a.sqrt
  rw [a.posSemidef_sqrt.1.eq,mul_assoc,← (commute_sqrt a h).eq,← mul_assoc,
    a.sqrt_mul_self] at v
  exact v

theorem pd_of_unit (a : A.PosSemidef) (u : IsUnit A) : A.PosDef := by
  refine ⟨a.1,fun v hv => (a.2 v).lt_of_ne' ?_⟩
  intro h
  apply hv
  apply mulVec_injective_of_isUnit u
  rw [(a.dotProduct_mulVec_zero_iff v).mp h,mulVec_zero]

theorem pd_prod (a : A.PosDef) (b : B.PosDef) (h : Commute A B) : (A*B).PosDef :=
  pd_of_unit (psd_prod a.posSemidef b.posSemidef h) (a.isUnit.mul b.isUnit)

theorem inv_commute (a : A.PosDef) (h : Commute A B) : Commute A⁻¹ B := by
  have u := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp a.isUnit)
  apply a.isUnit.mul_right_inj.mp
  rw [← mul_assoc,u,one_mul,← mul_assoc,h.eq,mul_assoc,u,mul_one]

end
end UnitalOrders
