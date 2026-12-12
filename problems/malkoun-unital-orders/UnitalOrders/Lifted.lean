import UnitalOrders.Cancel
import UnitalOrders.Dirichlet

/-! # From the certificate to the weighted trace inequality -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
theorem two_tests (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    5 * tr (Y*Y) + tr (X * (lhs A B C * X * squares A B C)) ≥
      5 * tr (Y * (squares A B C * X + phi A B C X)) := by
  let g : Free.Inputs ι := ⟨A,B,X,Y⟩
  have v := Lift.six_nonneg g a b c e hx hy
  rw [pairing_eq g e hx hy ((((a.pow 2).add (b.pow 2)).add (c.pow 2)).1)] at v
  dsimp only [g] at v
  linarith only [v]

omit [DecidableEq ι] in
theorem phi_scale (A B C X : Mat ι) (m : ℤ) :
    phi A B C (m • X) = m • phi A B C X := by
  simp only [phi,mul_smul_comm,smul_mul_assoc,smul_add]

theorem scaled_tests (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    5 * tr (Y * (squares A B C * X + phi A B C X)) ≤
      tr (Y*Y) + 5 * tr (X * (lhs A B C * X * squares A B C)) := by
  have hx' : ((5:ℤ) • X).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,hx.eq]
  have v := two_tests a b c e hx' hy
  simp only [phi_scale,smul_mul_assoc,mul_smul_comm,← smul_add,tr_int,Int.cast_ofNat] at v
  linarith only [v]

theorem channel_compare (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    {x y : ι → ℝ} (h : Opposite x y) :
    tr (diagR y * (squares A B C * diagR x)) ≤ tr (diagR y * phi A B C (diagR x)) := by
  simp only [squares,phi,add_mul,mul_add,tr_add]
  exact add_le_add (add_le_add (tr_compare a.1 h) (tr_compare b.1 h)) (tr_compare c.1 h)

theorem weighted_trace (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) {x y : ι → ℝ} (h : Opposite x y)
    (u : lhs A B C * diagR x = diagR y) :
    5 * tr (diagR x * diagR y * squares A B C) ≤ tr (diagR y * diagR y) := by
  have v := scaled_tests a b c e (diagR_herm x) (diagR_herm y)
  rw [u,mul_add,tr_add,← mul_assoc (diagR x)] at v
  have hc := channel_compare a b c h
  have eq : tr (diagR y * (squares A B C * diagR x)) =
      tr (diagR x * diagR y * squares A B C) := by
    rw [← mul_assoc,tr_rot,mul_assoc]
  rw [eq] at v hc
  linarith only [v,hc]

end
end UnitalOrders
