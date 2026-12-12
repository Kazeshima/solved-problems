import SemiBaxter.Limit

/-!
The common series is constructed from one proper fixed point. The
auxiliary series P sums the differences between consecutive columns.
-/

noncomputable section
namespace SemiBaxter

open Finset

def transverse (r : Op) : ℕ → Op
  | 0 => r
  | k + 1 => X * transverse r k + (r - 1) * r ^ (k + 1)

def step (r : Op) : Op := 1 + t * (X * columns (transverse r) * r)

theorem transverse_agree {n : ℕ} {a b : Op} (h : Agree n a b) (k : ℕ) :
    Agree n (transverse a k) (transverse b k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ((Agree.rfl n X).mul ih).add
      ((h.sub (Agree.rfl n 1)).mul (h.pow (k + 1)))

def R : Op := limitOf step
def C : Op := columns (transverse R)
def P : Op := columns (fun i => R ^ (i + 1))
def D : Op := (R - 1) * P
def K : Op := columns (fun i => ∑ j ∈ range i, X ^ j)

theorem R_left : R = 1 + t * (X * C * R) := by
  apply limitOf_eq step
  intro n a b h
  exact (Agree.rfl _ 1).add
    (((Agree.rfl n X).mul (Agree.cols (transverse_agree h))).mul h).later

theorem inv_left : (1 - t * (X * C)) * R = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  exact sub_eq_of_eq_add R_left

theorem inv_right : R * (1 - t * (X * C)) = 1 := by
  have hh : (1 - t * (X * C)) * (R * (1 - t * (X * C)) - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, inv_left, one_mul, mul_one, sub_self]
  rw [sub_mul, one_mul, mul_assoc] at hh
  exact sub_eq_zero.mp (no_constant_loop _ _ (sub_eq_zero.mp hh))

theorem R_right : R = 1 + t * (R * X * C) := by
  have h := inv_right
  rw [mul_sub, mul_one, t_move, ← mul_assoc R] at h
  exact sub_eq_iff_eq_add.mp h

theorem R_sub : R - 1 = t * (R * X * C) := by
  nth_rw 1 [R_right]
  exact add_sub_cancel_left _ _

theorem R_sub_left : R - 1 = t * (X * C * R) := by
  nth_rw 1 [R_left]
  exact add_sub_cancel_left _ _

theorem RXC : R * (X * C) = X * C * R := by
  apply PowerSeries.mul_X_cancel
  change _ * t = _ * t
  rw [comm_t, comm_t (X * C * R), ← mul_assoc R, ← R_sub, ← R_sub_left]

theorem Ce : C * e = R * e := column_zero (transverse R)

theorem Pe : P * e = C * e := by
  rw [Ce, P, column_zero, pow_one]

theorem Ke : K * e = 0 := by
  simp only [K, column_zero, range_zero, sum_empty, zero_mul]

theorem PX : P * X = R * P := by
  apply col_ext
  intro k
  rw [mul_assoc P, ← pow_succ', P, column_eq, mul_assoc R, mul_assoc R, column_eq,
    pow_succ' R (k + 1), mul_assoc]

theorem DX : D * X = R * D := by
  rw [D, mul_assoc, PX]
  noncomm_ring

theorem D_P : D = P * (X - 1) := by
  rw [D, mul_sub, mul_one, PX, sub_mul, one_mul]

theorem D_step : D = t * (X * C * P * X) := by
  rw [D, R_sub_left, mul_assoc t, mul_assoc (X * C), ← PX, mul_assoc (X * C)]

theorem CX : C * X = X * C + D := by
  apply col_ext
  intro k
  rw [mul_assoc C, ← pow_succ', add_mul, add_mul, mul_assoc X, mul_assoc X,
    D, mul_assoc (R - 1), mul_assoc (R - 1), P, column_eq, C, column_eq,
    column_eq, transverse, add_mul, mul_assoc, mul_assoc]

theorem KX : K * X = K + 1 := by
  apply col_ext
  intro k
  rw [mul_assoc K, ← pow_succ', add_mul, one_mul, add_mul, K, column_eq, column_eq,
    sum_range_succ, add_mul]

theorem K_comm : K * X = X * K + e := by
  apply col_ext
  intro k
  rw [mul_assoc K, ← pow_succ', add_mul, add_mul, mul_assoc X, mul_assoc X, eXp, ee,
    K, column_eq, column_eq, sum_range_succ', pow_zero, add_mul, one_mul,
    ← mul_assoc X, mul_sum]
  simp only [pow_succ']

theorem XK : (X - 1) * K = 1 - e := by
  rw [sub_mul, one_mul, eq_sub_iff_add_eq.mpr K_comm.symm, KX]
  abel

end SemiBaxter
