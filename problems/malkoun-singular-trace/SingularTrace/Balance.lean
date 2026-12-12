import SingularTrace.Faithful

/-! # A short sum of squares for the trace gap at the identity -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι]

namespace Cubic

def pos (a b c x : Mat ι) := 4 • a - b - c + x
def test (a b c y z : Mat ι) := 4 • a - 2 • b - 2 • c - (y + z)
def extra (a b c y z : Mat ι) := 24 • a + 8 • (b + c) + 6 • (y + z)

def cost (a b c x y z : Mat ι) :=
  let H := test a b c y z
  let L := 3 • a + (y + z)
  let M := 6 • (b - c) + (y - z)
  2 * T a H H + 2 * T (pos a b c x) H H + 28 * T a x x +
    T x L L + 71 * T x a a + 2 * T x M M + T x (y-z) (y-z)

private def subtract (a b c x y z : Mat ι) :=
  cost a b c x y z - T (extra a b c y z) (pos a b c x) x

private def delta (a b c : Mat ι) :=
  let S := a + b + c
  6 * (T a a a + T b b b + T c c c) + T S S S -
    5 * (T S a a + T S b b + T S c c)

set_option maxHeartbeats 3000000 in
private theorem polynomial (a b c x y z : Mat ι) :
    subtract a b c x y z + subtract b c a y z x + subtract c a b z x y =
      72 * delta a b c := by
  simp only [subtract, cost, delta, pos, test, extra,
    add1, add2, add3, sub1, sub2, sub3, scale1, scale2, scale3, sym12, sym23, Nat.cast_ofNat]
  ring

variable [DecidableEq ι]

private theorem delta_eq (a b c : Mat ι) :
    delta a b c = 2 * (tr (lhs a b c) - 5 * tr (prodM a b c)) := by
  simp only [delta, lhs, prodM, cubes, squares, sumM, T, tr_add, tr_int, Int.cast_ofNat,
    pow_succ, pow_zero, one_mul, mul_add, mul_assoc]
  ring

structure Split (a b c x : Mat ι) : Prop where
  a_psd : a.PosSemidef
  x_psd : x.PosSemidef
  p_psd : (pos a b c x).PosSemidef
  orth : pos a b c x * x = 0

variable {a b c x y z : Mat ι}

omit [DecidableEq ι] in
private theorem remove (h : Split a b c x) (y z : Mat ι) :
    subtract a b c x y z = cost a b c x y z := by
  rw [subtract, mixed h.p_psd.1 h.x_psd.1 h.orth, sub_zero]

theorem balance (ha : Split a b c x) (hb : Split b c a y) (hc : Split c a b z) :
    cost a b c x y z + cost b c a y z x + cost c a b z x y =
      144 * (tr (lhs a b c) - 5 * tr (prodM a b c)) := by
  rw [← remove ha, ← remove hb, ← remove hc, polynomial, delta_eq]
  ring

end Cubic
end
end SingularTrace
