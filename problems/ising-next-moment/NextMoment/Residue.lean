import NextMoment.Second
import Mathlib.Data.Nat.Choose.Sum

/-! A coefficient extractor for w = 4z/(1+z)², requiring no analytic convergence. -/

namespace NextMoment
noncomputable section
namespace HighField
open PowerSeries Finset
variable {P Q : Series} {n i d : ℕ}

def plus : Series := 1 + X
def spin : Series := (1 - X) * plus⁻¹
def fieldVar : Series := C ℝ 4 * (X * (plus⁻¹)^2)
def linear (n : ℕ) (P : Series) := coeff ℝ n (plus^(2*n) * P)

@[simp] theorem constant_plus : constantCoeff ℝ plus = 1 := by simp [plus]

@[simp] theorem inv_plus : plus * plus⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem coeff_plus (k n : ℕ) (hn : n ≤ k) :
    coeff ℝ n (plus^k) = k.choose n := by
  rw [plus,add_comm,add_pow,map_sum,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [one_pow,mul_one,← map_natCast (C ℝ),coeff_mul_C,coeff_X_pow,if_pos rfl,one_mul]
  · intro j _ hj
    rw [one_pow,mul_one,← map_natCast (C ℝ),coeff_mul_C,coeff_X_pow,if_neg (Ne.symm hj),zero_mul]

theorem linear_spin (n : ℕ) : linear n spin = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [linear,spin,coeff_zero_eq_constantCoeff,constantCoeff_inv]
  | succ n =>
    have he : plus^(2*(n+1)) * spin = plus^(n+n+1) * (1-X) := by
      rw [spin,show 2*(n+1) = n+n+1+1 by omega,pow_succ]
      calc
        _ = plus^(n+n+1) * (1-X) * (plus * plus⁻¹) := by ring
        _ = _ := by rw [inv_plus,mul_one]
    rw [linear,he,mul_sub,mul_one,map_sub,coeff_succ_mul_X,coeff_plus _ _ (by omega),
      coeff_plus _ _ (by omega),if_neg (by omega)]
    have hs := Nat.choose_symm (show n ≤ n+n+1 by omega)
    rw [show n+n+1-n = n+1 by omega] at hs
    rw [hs,sub_self]

theorem linear_succ (n : ℕ) (P : Series) : linear (n+1) (fieldVar * P) = 4 * linear n P := by
  have he : plus^(2*(n+1)) * (fieldVar * P) =
      C ℝ 4 * (X * (plus^(2*n) * P)) := by
    rw [fieldVar,show 2*(n+1) = 2*n+2 by omega,pow_add]
    calc
      _ = C ℝ 4 * (X * (plus^(2*n) * P)) * (plus * plus⁻¹)^2 := by ring
      _ = _ := by rw [inv_plus,one_pow,mul_one]
  rw [linear,he,coeff_C_mul,coeff_succ_X_mul,linear]

theorem linear_zero (P : Series) : linear 0 P = constantCoeff ℝ P := by
  simp [linear,coeff_zero_eq_constantCoeff]

theorem linear_basis (i n : ℕ) :
    linear n (fieldVar^i * spin) = if i = n then 4^n else 0 := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero,one_mul,linear_spin]
    cases n <;> simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    cases n with
    | zero => simp [linear_zero,fieldVar]
    | succ n =>
      rw [linear_succ,ih,pow_succ']
      by_cases e : i = n <;> simp [e]

end HighField
end
end NextMoment
