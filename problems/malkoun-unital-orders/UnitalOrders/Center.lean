import UnitalOrders.Commute

/-! # A common positive multiplier on the two cubic outputs -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
structure CentralData (A B C K : Mat ι) : Prop where
  a : A.PosSemidef
  b : B.PosSemidef
  c : C.PosSemidef
  e : sumM A B C = 1
  d : K.PosDef
  u : Commute K A
  v : Commute K B
  w : Commute K C

namespace CentralData

variable (g : CentralData A B C K)
include g

theorem kleft : Commute K (lhs A B C) := by
  rw [lhs,g.e,one_pow]
  exact ((((g.u.pow_right 3).add_right (g.v.pow_right 3)).add_right
    (g.w.pow_right 3)).smul_right (6:ℤ)).add_right (Commute.one_right _)

theorem ksquares : Commute K (squares A B C) :=
  ((g.u.pow_right 2).add_right (g.v.pow_right 2)).add_right (g.w.pow_right 2)

theorem kright : Commute K (rhs A B C) := by
  rw [rhs,prodM,g.e,one_mul]
  exact g.ksquares.smul_right _

theorem left : (K * lhs A B C).PosDef :=
  pd_prod g.d (left_positive g.a g.b g.c g.e) g.kleft

theorem right : (K * rhs A B C).PosDef :=
  pd_prod g.d (right_positive g.a g.b g.c g.e) g.kright

theorem basis (V : Uni ι) :
    CentralData (rotate V A) (rotate V B) (rotate V C) (rotate V K) := by
  refine ⟨g.a.conjTranspose_mul_mul_same (V : Mat ι),
    g.b.conjTranspose_mul_mul_same (V : Mat ι),
    g.c.conjTranspose_mul_mul_same (V : Mat ι),?_,?_,
    (commute_basis V).mpr g.u,(commute_basis V).mpr g.v,(commute_basis V).mpr g.w⟩
  · rw [sumM,← rotate_add,← rotate_add,← sumM,g.e,rotate,mul_one,unitary.coe_star_mul_self]
  · have u : IsUnit (V : Mat ι) :=
      ⟨⟨(V : Mat ι),star (V : Mat ι),V.2.2,V.2.1⟩,rfl⟩
    exact g.d.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit u)

theorem scalar_tests {p w : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hl : K * lhs A B C = diagR p) (hw : Admissible p w) :
    ∃ x : ι → ℝ, (∀ i, p i * x i ^ 2 = w i) ∧ Opposite x (fun i => p i * x i) ∧
      Commute K (diagR x) := by
  obtain ⟨x,hx,hxy⟩ := tests hp hw
  refine ⟨x,hx,hxy,?_⟩
  have uk := (Commute.refl K).mul_right g.kleft
  rw [hl] at uk
  symm
  apply diag_commute uk.symm
  intro i j h
  have z := hxy i j
  dsimp only at z
  rw [h,← mul_sub] at z
  have hs : p j * (x i - x j) ^ 2 ≤ 0 := by
    rw [sq,mul_left_comm]; exact z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hs (hp j)) (sq_nonneg _)))

end CentralData

end
end UnitalOrders
