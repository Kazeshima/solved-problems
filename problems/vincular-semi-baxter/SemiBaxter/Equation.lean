import SemiBaxter.Intertwine

/-!
The stack operator satisfies the two-label generating-tree equation.
-/

noncomputable section
namespace SemiBaxter

theorem DK : D * K = P - C * e := by
  rw [D_P, mul_assoc, XK, mul_sub, mul_one, Pe]

theorem balance : D * (C + K) + C * (D + e) = C * P * X := by
  rw [mul_add, DK, DC, mul_add, D_P]
  noncomm_ring

theorem comm_balance :
    C * (C + K) * X = X * C * (C + K) + C * P * X := by
  rw [mul_assoc, add_mul, CX, K_comm, ← balance]
  calc
    _ = C * X * (C + K) + C * (D + e) := by noncomm_ring
    _ = _ := by rw [CX]; noncomm_ring

def errorOp : Op := C - 1 - t * (X * C * (C + K))

theorem error_e : errorOp * e = 0 := by
  unfold errorOp
  rw [sub_mul, sub_mul, one_mul, mul_assoc t, mul_assoc (X * C), add_mul,
    Ke, add_zero]
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr Ce_step)

theorem error_X : errorOp * X = X * errorOp := by
  unfold errorOp
  rw [sub_mul, sub_mul, one_mul, CX, mul_assoc t, mul_assoc X C (C + K),
    mul_assoc X (C * (C + K)) X, comm_balance, mul_sub X, t_move X, D_step]
  noncomm_ring

theorem equation : C = 1 + t * (X * C * (C + K)) := by
  have h : errorOp = 0 := cyclic_zero error_e error_X
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

theorem C_right : C = 1 + t * (R * X * C * (1 + K)) := by
  have hl : L * C = 1 + t * (X * C * K) := by
    rw [L, sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add]
    calc
      C = 1 + t * (X * C * (C + K)) := equation
      _ = _ := by noncomm_ring
  calc
    C = R * (L * C) := by rw [← mul_assoc, RL, one_mul]
    _ = R + t * (R * X * C * K) := by
      rw [hl, mul_add, mul_one, t_move, ← mul_assoc R, ← mul_assoc R]
    _ = _ := by nth_rw 1 [R_right]; noncomm_ring

end SemiBaxter
