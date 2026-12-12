import UnitalOrders.Center

/-! # Passing a central multiplier through the Dirichlet form -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
theorem multiplied_cross (k : K.PosSemidef) (a : A.IsHermitian) (h : Commute K A)
    {x y : ι → ℝ} (e : Commute K (diagR x)) (ho : Opposite x y) :
    tr (diagR y * (A ^ 2 * (K * diagR x))) ≤ tr (diagR y * (A * (K * diagR x) * A)) := by
  have ha := commute_sqrt k h
  have hx := commute_sqrt k e
  have hv := tr_compare (herm_prod a k.posSemidef_sqrt.1 ha.symm) ho
  have s : (A * k.sqrt)^2 = A^2 * K := by rw [ha.symm.mul_pow,k.sq_sqrt]
  have z : A*k.sqrt*diagR x*(A*k.sqrt) = A*(K*diagR x)*A := by
    calc
      _ = A * (k.sqrt * (diagR x * (A*k.sqrt))) := by simp only [mul_assoc]
      _ = _ := by
        rw [← ha.eq,← mul_assoc (diagR x),← hx.eq,← mul_assoc k.sqrt,
          ← mul_assoc k.sqrt,k.sqrt_mul_self]
        simp only [mul_assoc]
  rw [s,z,mul_assoc (A^2)] at hv
  exact hv

namespace CentralData

variable (g : CentralData A B C K)
include g

theorem kcross {x y : ι → ℝ} (e : Commute K (diagR x)) (h : Opposite x y) :
    tr (diagR y * (squares A B C * (K * diagR x))) ≤
      tr (diagR y * phi A B C (K * diagR x)) := by
  simp only [squares,phi,add_mul,mul_add,tr_add]
  exact add_le_add (add_le_add (multiplied_cross g.d.posSemidef g.a.1 g.u e h)
    (multiplied_cross g.d.posSemidef g.b.1 g.v e h))
    (multiplied_cross g.d.posSemidef g.c.1 g.w e h)

theorem weighted_trace {x y : ι → ℝ} (e : Commute K (diagR x)) (h : Opposite x y)
    (u : K * lhs A B C * diagR x = diagR y) :
    tr (diagR x * diagR y * (K * rhs A B C)) ≤ tr (diagR y * diagR y) := by
  have v := scaled_tests g.a g.b g.c g.e (herm_prod g.d.1 (diagR_herm x) e) (diagR_herm y)
  have he : lhs A B C * (K * diagR x) = diagR y := by
    rw [← mul_assoc,← g.kleft.eq,u]
  rw [he,mul_add,tr_add] at v
  have hc := g.kcross e h
  have e1 : tr (diagR y * (squares A B C * (K * diagR x))) =
      tr (K * diagR x * (diagR y * squares A B C)) := by
    rw [tr_rot (K * diagR x)]
    simp only [mul_assoc]
  have e2 : tr (diagR x * diagR y * (K * rhs A B C)) =
      5 * tr (K * diagR x * (diagR y * squares A B C)) := by
    rw [rhs,prodM,g.e,one_mul,mul_smul_comm,mul_smul_comm,tr_int,Int.cast_ofNat,g.ksquares.eq,
      ← mul_assoc (diagR x * diagR y),tr_rot _ K]
    simp only [mul_assoc]
  rw [e1] at v hc
  rw [e2]
  linarith only [v,hc]

theorem support {p w : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hl : K * lhs A B C = diagR p) (hw : Admissible p w) :
    (∑ i, ((K * rhs A B C) i i).re * w i) ≤ ∑ i, p i * w i := by
  obtain ⟨x,hx,hxy,e⟩ := g.scalar_tests hp hl hw
  have v := g.weighted_trace e hxy (by rw [hl,diagR_mul])
  obtain ⟨h1,h2⟩ := diagR_sq p x w hx
  rw [h1,h2,tr_diagR,tr_diagR] at v
  simpa only [diagR,diagonal_apply_eq,Complex.ofReal_re,mul_comm] using v

end CentralData

end
end UnitalOrders
