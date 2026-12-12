import UnitalOrders.Certificate

/-! # Removing the skew terms in the two operator identities -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def phi (A B C X : Mat ι) := A*X*A + B*X*B + C*X*C

def off (A X : Mat ι) := A*(A*X - X*A)*A

omit [DecidableEq ι] in
theorem tr_bracket (F X : Mat ι) : tr (X * (F*X-X*F)) = 0 := by
  rw [mul_sub,tr_sub,← mul_assoc,tr_rot (X*F),sub_self]

omit [DecidableEq ι] in
theorem tr_off (A X : Mat ι) : tr (X * off A X) = 0 := by
  have e := tr_rot (X*A*A) (X*A)
  simp only [mul_assoc] at e
  simp only [off,mul_sub,sub_mul,mul_assoc,tr_sub,e,sub_self]

omit [DecidableEq ι] in
theorem tr_dual (A X Y : Mat ι) :
    tr (X * (A * Y * A)) = tr (Y * (A * X * A)) := by
  simpa only [mul_assoc] using tr_rot (X*A) (Y*A)

omit [DecidableEq ι] in
theorem tr_phi (A B C X Y : Mat ι) :
    tr (X * phi A B C Y) = tr (Y * phi A B C X) := by
  simp only [phi,mul_add,tr_add,tr_dual A X Y,tr_dual B X Y,tr_dual C X Y]

omit [DecidableEq ι] in
theorem tr_reverse {X Y F : Mat ι} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hf : F.IsHermitian) : tr (X * (F * Y)) = tr (Y * (F * X)) := by
  rw [← tr_star,conjTranspose_mul,conjTranspose_mul,hx.eq,hy.eq,hf.eq,mul_assoc]

open Lift Free

theorem read_quad (g : Inputs ι) {C : Mat ι} (e : sumM g.a g.b C = 1) :
    read g quad = squares g.a g.b C := by
  simp only [quad,read_add,read_mul,read_a,read_b,read_c g e,squares,sq]

theorem read_main (g : Inputs ι) {C : Mat ι} (e : sumM g.a g.b C = 1) :
    read g mainM = lhs g.a g.b C := by
  simp only [mainM,read_add,read_smul,read_mul,read_a,read_b,read_c g e,read_one,
    lhs,cubes,e,one_pow,pow_succ,pow_zero,one_mul]

theorem read_phi (g : Inputs ι) {C : Mat ι} (e : sumM g.a g.b C = 1) (u : Free) :
    read g (channel u) = phi g.a g.b C (read g u) := by
  simp only [channel,read_add,read_mul,read_a,read_b,read_c g e,phi]

theorem read_off (g : Inputs ι) (u : Free) :
    read g (comm u) = off (read g u) g.x := by
  simp only [Lift.comm,read_mul,read_sub,read_x,off]

theorem pairing_eq (g : Inputs ι) {C : Mat ι} (e : sumM g.a g.b C = 1)
    (hx : g.x.IsHermitian) (hy : g.y.IsHermitian) (hf : (squares g.a g.b C).IsHermitian) :
    pairing g liftPair =
      72 * tr (g.x * (lhs g.a g.b C * g.x * squares g.a g.b C)) + 360 * tr (g.y * g.y) -
      360 * tr (g.y * (squares g.a g.b C * g.x + phi g.a g.b C g.x)) := by
  rw [Lift.expand]
  simp only [outX,outY,read_sub,read_add,read_mul,read_smul,read_quad g e,read_main g e,
    read_phi g e,read_y,read_x,read_off]
  rw [mul_sub,mul_sub,mul_add,mul_sub g.y]
  simp only [mul_smul_comm,tr_add,tr_sub,tr_int,Int.cast_ofNat]
  rw [tr_bracket]
  simp only [mul_add,tr_add,tr_off,tr_reverse hx hy hf,tr_phi g.a g.b C g.x g.y]
  ring

end
end UnitalOrders
