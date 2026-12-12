import LastEntry.Transfer

/-! A telescoping change from a tail of a row to a single entry
of a column. All scalar identities are integral, including when
one or more marking weights are zero. -/

namespace LastEntry

def twist (b z : ℤ) : ℕ → MatrixOp
  | 0 => LinearMap.id
  | k+1 => (twist b z k).comp (factor (coeff b z k))

variable (b z y : ℤ) (i : ℕ) (u : Col)

theorem twist_zero : twist b z 0 u = u := rfl
theorem twist_succ :
    twist b z (i+1) u = twist b z i (factor (coeff b z i) u) := rfl

theorem factor_comm (c d : ℤ) :
    factor c (factor d u) = factor d (factor c u) := by
  funext n
  simp only [factor_apply]
  ring

theorem twist_factor (d : ℤ) :
    twist b z i (factor d u) = factor d (twist b z i u) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [twist_succ,factor_comm,ih,← twist_succ]

theorem r_second :
    y • r b z y 2 = factor (middle b z y 1) (r b z y 1) -
      y • r b z y 1 - (z*b) • r b z y 0 := by
  funext n
  simp only [factor_apply,middle,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r_def]
  rw [power_next,fast_apply,slow_succ,slow_zero,mu_zero,if_neg (by decide : 1 ≠ 0)]
  ring

theorem r_rec :
    y • r b z y (i+3) = factor (middle b z y (i+2)) (r b z y (i+2)) -
      factor (coeff b z i) (r b z y (i+1)) := by
  funext n
  simp only [factor_apply,middle,coeff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r_def]
  rw [power_next,fast_apply,fast_apply,slow_succ,mu_succ z i,
    if_neg (by omega : i+2 ≠ 0),if_neg (by omega : i+1 ≠ 0)]
  ring

theorem change_second :
    twist b z 1 ((z*b) • q b z y 2) = y^2 • r b z y 2 := by
  rw [twist_succ,twist_zero,map_smul,q_rec,q_first,smul_sub,
    ← map_smul,r_first,pow_two,mul_smul y y,r_second,smul_comm (z*b) y,
    smul_add (z*b),r_first,map_smul]
  funext n
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,map_smul]
  ring

theorem change_row :
    twist b z i ((z*b) • q b z y (i+1)) = y^(i+1) • r b z y (i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [twist_zero,pow_one,r_first]
  | one => exact change_second b z y
  | more i ih ik =>
    rw [twist_succ,map_smul,q_rec,smul_sub,← map_smul,map_sub,twist_factor,ik]
    rw [smul_comm (z*b) y,twist_succ,twist_factor,map_smul (twist b z i),ih]
    simp only [map_smul]
    rw [show i+2+1 = i+3 from rfl, pow_succ y (i+2),mul_smul,r_rec]
    funext n
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

end LastEntry
