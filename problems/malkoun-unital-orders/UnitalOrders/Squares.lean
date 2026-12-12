import UnitalOrders.Maps

/-! # The five lifted squares and the six label orders -/

open Matrix TraceSchur
open scoped Matrix ComplexOrder

namespace UnitalOrders
namespace Lift
open Free SingularTrace
/-- Start with cubesteak's five-square certificate (Math.SE 5147902).
The identity matrix in its affine term becomes the second test variable. -/
def forms (u v : Free) : List Square := [
  ⟨1,-6,[⟨2,1,1⟩,⟨3,u,1⟩,⟨-2,1,u⟩,⟨-1,u,u⟩,⟨3,v,v⟩]⟩,
  ⟨1,-6,[⟨2,1,1⟩,⟨2,u,1⟩,⟨-1,1,u⟩,⟨2,u,u⟩]⟩,
  ⟨3,-6,[⟨2,1,1⟩,⟨1,u,u⟩,⟨3,v,v⟩,⟨-1,u,v⟩,⟨1,v,u⟩]⟩,
  ⟨3,0,[⟨2,v,1⟩,⟨-1,1,v⟩,⟨-2,u,v⟩]⟩,
  ⟨3,0,[⟨-1,v,1⟩,⟨1,u,v⟩,⟨1,v,u⟩]⟩]

def packet (a b c : Free) := combine a (forms (a+a-b-c) (c-b))

def vc : Free := 1 - (va + vb)

def liftPair :=
  packet va vb vc + packet va vc vb +
  packet vb vc va + packet vb va vc +
  packet vc va vb + packet vc vb va

def quad : Free := va*va + vb*vb + vc*vc
def mainM : Free := (6:ℤ) • (va*va*va + vb*vb*vb + vc*vc*vc) + 1
def channel (z : Free) : Free := va*z*va + vb*z*vb + vc*z*vc
def comm (a : Free) : Free := a*(a*vx - vx*a)*a

def outX : Free :=
  (72:ℤ) • (mainM*vx*quad) + (108:ℤ) • (quad*vx - vx*quad) -
  (72:ℤ) • (comm va + comm vb + comm vc) -
  (180:ℤ) • (quad*vy + channel vy)

def outY : Free := (360:ℤ) • vy - (180:ℤ) • (quad*vx + channel vx)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Inputs ι)

theorem forms_valid {u v : Free} (hu : (read g u).IsHermitian) (hv : (read g v).IsHermitian) :
    ∀ p ∈ forms u v, Valid g p.terms := by
  simp [forms,Valid,hu,hv,isHermitian_one]

theorem packet_nonneg {a b c : Free} (ha : (read g a).PosSemidef)
    (hb : (read g b).PosSemidef) (hc : (read g c).PosSemidef)
    (hx : g.x.IsHermitian) (hy : g.y.IsHermitian) :
    0 ≤ pairing g (packet a b c) := by
  refine combine_nonneg g ha hx hy _ (forms_valid _ ?_ ?_)
  · simp only [read_add,read_sub]
    exact ((ha.1.add ha.1).sub hb.1).sub hc.1
  · rw [read_sub]; exact hc.1.sub hb.1

theorem read_c {c : Mat ι} (h : sumM g.a g.b c = 1) : read g vc = c := by
  simp only [vc,read_sub,read_add,read_a,read_b,read_one]
  rw [← h, sumM,add_comm,add_sub_cancel_right]

theorem six_nonneg {c : Mat ι} (ha : g.a.PosSemidef) (hb : g.b.PosSemidef) (hc : c.PosSemidef)
    (h : sumM g.a g.b c = 1) (hx : g.x.IsHermitian) (hy : g.y.IsHermitian) :
    0 ≤ pairing g liftPair := by
  have a : (read g va).PosSemidef := by rwa [read_a]
  have b : (read g vb).PosSemidef := by rwa [read_b]
  have d : (read g vc).PosSemidef := by rwa [read_c g h]
  simp only [liftPair,pairing_add]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (packet_nonneg g a b d hx hy) (packet_nonneg g a d b hx hy))
      (packet_nonneg g b d a hx hy)) (packet_nonneg g b a d hx hy))
      (packet_nonneg g d a b hx hy)) (packet_nonneg g d b a hx hy)

end

end Lift

end UnitalOrders
