import SingularTrace.Weight

/-! # The cubic target, summed over all permutations of the labels -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def sumM (A B C : Mat ι) := A + B + C
def squares (A B C : Mat ι) := A ^ 2 + B ^ 2 + C ^ 2
def cubes (A B C : Mat ι) := A ^ 3 + B ^ 3 + C ^ 3
def lhs (A B C : Mat ι) := (6 : ℤ) • cubes A B C + sumM A B C ^ 3
def prodM (A B C : Mat ι) := sumM A B C * squares A B C
def rhs (A B C : Mat ι) := (5 : ℤ) • prodM A B C

def gap (W : Uni ι) (A B C : Mat ι) :=
  4 * tr (lhs A B C) + 5 * tr (prodM A B C) - 25 * tr (prodM A B C * (W : Mat ι))

omit [DecidableEq ι] in
theorem tr_int (n : ℤ) (A : Mat ι) : tr (n • A) = n * tr A := by
  simp only [tr, trace_smul, Complex.re_zsmul]
  simp [zsmul_eq_mul]

omit [DecidableEq ι] in
private theorem rot (A B C : Mat ι) :
    tr (A * (B * C)) = tr (B * (C * A)) := by rw [tr_rot A, mul_assoc]

private theorem expand_cube (a b c : Mat ι) :
    tr (sumM a b c ^ 3) =
      tr (cubes a b c) + 3 * (tr (a * (b * b)) + tr (a * (c * c)) +
      tr (b * (a * a)) + tr (b * (c * c)) + tr (c * (a * a)) + tr (c * (b * b))) +
      3 * (tr (a * (b * c)) + tr (a * (c * b))) := by
  simp only [sumM, cubes, pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc, tr_add]
  linarith only [rot a b b, rot b b a, rot a c c, rot c c a,
    rot b a a, rot a a b, rot b c c, rot c c b,
    rot c a a, rot a a c, rot c b b, rot b b c,
    rot a b c, rot b c a, rot a c b, rot c b a]

private theorem orbit_value (W : Uni ι) (u : Six ι) :
    99 * sym W u ⟨0,0,0,2,2,2⟩ + 102 * sym W u ⟨0,1,1,2,2,2⟩ +
      24 * sym W u ⟨0,1,2,2,2,2⟩ - 75 * sym W u ⟨0,0,0,2,2,3⟩ -
      150 * sym W u ⟨0,1,1,2,2,3⟩ = 6 * gap W u.a u.b u.c := by
  have ea (v : Six ι) : v.get 0 = v.a := rfl
  have eb (v : Six ι) : v.get 1 = v.b := rfl
  have ec (v : Six ι) : v.get 2 = v.c := rfl
  rw [gap, lhs, tr_add, tr_int, expand_cube]
  simp only [sym, Six.orbit, value, ea, eb, ec, Six.next, Six.flip, show val 2 = 0 by rfl,
    show val 3 = 1 by rfl, pw_zero, pw_one, mul_one, prodM, cubes, squares, sumM,
    pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc, tr_add, Int.cast_ofNat]
  linarith only [rot u.a u.b u.c, rot u.b u.c u.a, rot u.a u.c u.b, rot u.c u.b u.a]

theorem target_eval (W : Uni ι) {u : Six ι} (hu : u.Herm) (h : Route) (k : ℤ) :
    (target h k).eval (price W u) = k * (6 * gap W u.a u.b u.c) := by
  rw [← orbit_value W u]
  simp only [target, Tally.eval_add, put_eval W hu, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring

end
end SingularTrace
