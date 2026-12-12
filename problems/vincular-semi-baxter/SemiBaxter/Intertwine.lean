import SemiBaxter.Operators

/-!
The operator identity that relates the two generating trees. Multiplication
means composition, so no commuting of X and C is allowed.
-/

noncomputable section
namespace SemiBaxter

def L : Op := 1 - t * (X * C)
def Q : Op := D * C - (C - 1) * P

theorem LR : L * R = 1 := inv_left
theorem RL : R * L = 1 := inv_right

theorem kill {A : Op} (h : L * A = 0) : A = 0 := by
  have hh := congrArg (fun z => R * z) h
  dsimp only at hh
  rwa [← mul_assoc, RL, one_mul, mul_zero] at hh

theorem CL : C * L - L * C = -(t * (D * C)) := by
  unfold L
  rw [mul_sub, sub_mul, t_move, ← mul_assoc C, CX]
  noncomm_ring

theorem RC : R * C - C * R = -(t * (R * D * C * R)) := by
  calc
    _ = R * (C * L - L * C) * R := by
      rw [mul_sub, sub_mul, ← mul_assoc R L, RL, one_mul, mul_assoc R (C * L),
        mul_assoc C L, LR, mul_one]
    _ = _ := by rw [CL, mul_neg, t_move, neg_mul]; noncomm_ring

theorem D_step' : D = t * (X * C * R * P) := by
  rw [D_step, mul_assoc (X * C), PX, ← mul_assoc (X * C)]

theorem DD : D * D = t * (R * D * C * R * P) := by
  calc
    D * D = D * (t * (X * C * R * P)) := by rw [← D_step']
    _ = _ := by
      rw [t_move, ← mul_assoc D, ← mul_assoc D, ← mul_assoc D, DX]

theorem QX : Q * X = R * Q := by
  unfold Q
  rw [sub_mul, mul_assoc D, CX, mul_add, DD, ← mul_assoc D, DX,
    mul_assoc (C - 1), PX]
  have h := congrArg (fun z => z * P) RC
  dsimp only at h
  rw [neg_mul, mul_assoc t] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  noncomm_ring

theorem Ce_step : C * e = e + t * (X * C * (C * e)) := by
  calc
    _ = (1 + t * (X * C * R)) * e := by rw [← R_left, Ce]
    _ = _ := by rw [add_mul, one_mul, mul_assoc t, mul_assoc (X * C), ← Ce]

theorem LD : L * D = t * (X * C * P) := by
  rw [D, ← mul_assoc, mul_sub, LR, mul_one, L]
  noncomm_ring

theorem LD_Ce : L * D * (C * e) = t * ((X * C + D * C) * (C * e)) := by
  calc
    _ = L * D * (e + t * (X * C * (C * e))) := by rw [← Ce_step]
    _ = _ := by
      rw [mul_add, t_move, ← mul_assoc (L * D), ← mul_assoc (L * D), mul_assoc L D X,
        DX, ← mul_assoc L R, LR, one_mul, LD, mul_assoc t, mul_assoc (X * C), Pe,
        add_mul, mul_add]

theorem Qe : Q * e = 0 := by
  apply kill
  have hj : (C - 1) * (C * e) = t * ((X * C + D) * C * (C * e)) := by
    rw [← CX, sub_mul, one_mul]
    have hc : C * (C * e) = C * e + t * (C * X * C * (C * e)) := by
      calc
        _ = C * (e + t * (X * C * (C * e))) := by rw [← Ce_step]
        _ = _ := by rw [mul_add, t_move, ← mul_assoc C, ← mul_assoc C]
    rw [hc, add_sub_cancel_left]
  rw [Q, sub_mul, mul_assoc D, mul_assoc (C - 1), Pe, mul_sub,
    ← mul_assoc L D, LD_Ce]
  have hm : L * ((C - 1) * (C * e)) = (C - 1) * (C * e) -
      t * (X * C * ((C - 1) * (C * e))) := by
    rw [L, sub_mul, one_mul, mul_assoc]
  rw [hm]
  nth_rw 1 [hj]
  noncomm_ring

theorem DC : D * C = (C - 1) * P :=
  sub_eq_zero.mp (cyclic_zero Qe QX)

end SemiBaxter
