import LastEntry.Columns
import Mathlib.Tactic.LinearCombination

/-! The two boundary sequences, obtained from powers of the unrestricted
transition matrix. No infinite matrix products occur. -/

namespace LastEntry
open Finset

def power (T : MatrixOp) : ℕ → MatrixOp
  | 0 => LinearMap.id
  | m+1 => T.comp (power T m)

variable (T : MatrixOp) (b z y : ℤ) (i m : ℕ) (u : Col)

@[simp] theorem power_zero : power T 0 u = u := rfl
theorem power_next : power T (m+1) u = T (power T m u) := rfl
theorem power_more : power T (m+1) u = power T m (T u) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [power_next,ih,← power_next]

def moments (b z y : ℤ) : MatrixOp where
  toFun v := fun n => power (fast b z y) n v 0
  map_add' v w := by funext n; simp
  map_smul' c v := by funext n; exact congrFun (map_smul (power (fast b z y) n) c v) 0

def q (b z y : ℤ) (i : ℕ) : Col := moments b z y (tailCol i)
def r (b z y : ℤ) (i : ℕ) : Col :=
  fun m => power (fast b z y) m (basis 0) i

theorem q_def : q b z y i m = power (fast b z y) m (tailCol i) 0 := rfl
theorem r_def : r b z y i m = power (fast b z y) m (basis 0) i := rfl

theorem front_moments :
    front (moments b z y u) = moments b z y (fast b z y u) := by
  funext n
  exact congrFun (power_more (fast b z y) n u) 0

def factor (c : ℤ) : MatrixOp := front + c • LinearMap.id
theorem factor_apply (c : ℤ) : factor c u i = u (i+1) + c*u i := rfl

def coeff (b z : ℤ) (i : ℕ) := (b-1) * mu z i
def middle (b z y : ℤ) (i : ℕ) := y - mu z i - (b-1)

theorem tail_step : tailCol i - tailCol (i+1) = basis i := by
  funext j
  rcases lt_trichotomy i j with h|h|h
  · simp [tailCol,h.le,h.ne,basis,Nat.succ_le_iff,h]
  · simp [tailCol,h,basis]
  · simp [tailCol,not_le_of_gt h,not_le_of_gt (Nat.lt_succ_of_lt h),basis,h.ne']

theorem fast_first : fast b z y (basis 0) = (z*b) • tailCol 0 := by
  funext j
  rw [fast_apply,slow_basis]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases j <;> simp [basis,tailCol]
  ring

theorem fast_basis :
    fast b z y (basis (i+1)) = y • basis i +
      (mu z (i+1)+(b-1)) • basis (i+1) +
      (b*mu z (i+1)) • tailCol (i+2) := by
  funext j
  rw [fast_apply,slow_basis]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases j with
  | zero => simp [basis]; ring
  | succ j => by_cases h : i = j <;> simp [basis,h] <;> ring

theorem tail_rec :
    fast b z y (tailCol (i+2)) + coeff b z i • tailCol (i+2) =
      fast b z y (tailCol (i+1)) +
        middle b z y (i+1) • tailCol (i+1) - y • tailCol i := by
  have he := fast_basis b z y i
  rw [← tail_step,← tail_step,map_sub] at he
  funext j
  have hh := congrFun he j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coeff,middle]
  rw [mu_succ] at hh ⊢
  linear_combination -hh

theorem q_rec :
    factor (coeff b z i) (q b z y (i+2)) =
      factor (middle b z y (i+1)) (q b z y (i+1)) - y • q b z y i := by
  have he := congrArg (moments b z y) (tail_rec b z y i)
  simp only [map_add,map_sub,map_smul,← front_moments] at he
  exact he

theorem q_first : q b z y 0 = q b z y 1 + r b z y 0 := by
  have ht := tail_step 0
  rw [sub_eq_iff_eq_add',eq_comm] at ht
  rw [q,← ht,map_add]; rfl

theorem r_first : (z*b) • q b z y 1 = y • r b z y 1 := by
  have hh : front (r b z y 0) = (z*b) • q b z y 0 := by
    change front (moments b z y (basis 0)) = _
    rw [front_moments,fast_first,map_smul]; rfl
  rw [q_first] at hh
  funext m
  have he := congrFun hh m
  change power (fast b z y) (m+1) (basis 0) 0 =
    z*b * (q b z y 1 m + r b z y 0 m) at he
  rw [power_next,fast_zero,← r_def,← r_def] at he
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_add,mul_comm z b] at he
  rw [mul_comm z b]
  exact (add_right_cancel he).symm

end LastEntry
