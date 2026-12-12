import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact tests with zero or one coefficient variation. -/

noncomputable section
namespace SmallCoupling.Sign
open Finset

def eval (d : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range (d+1), c i*x^i

def reverseScale (d : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (d+1), c i*x^i*(1-x)^(d-i)

theorem reverse_first (d : ℕ) (c : ℕ → ℝ) : reverseScale d c 0 = c 0 := by
  rw [reverseScale,sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem reverse_last (d : ℕ) (c : ℕ → ℝ) : reverseScale d c 1 = c d := by
  rw [reverseScale,sum_eq_single d]
  · simp
  · intro j hj e
    have t : d-j ≠ 0 := by rw [mem_range] at hj; omega
    simp [t]
  simp

theorem substitution {d : ℕ} (c : ℕ → ℝ) {x : ℝ} (h : x < 1) :
    (1-x)^d * eval d c (x/(1-x)) = reverseScale d c x := by
  rw [eval,reverseScale,mul_sum]
  apply sum_congr rfl
  intro i hi
  have t := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : (1-x)^d = (1-x)^(d-i) * (1-x)^i := by rw [← pow_add,Nat.sub_add_cancel t]
  have z : (1-x)^i ≠ 0 := pow_ne_zero i (sub_pos.mpr h).ne'
  rw [e,div_pow,← mul_div_assoc,← mul_div_assoc,div_eq_iff z]
  ring

variable {d r : ℕ} {c : ℕ → ℝ}

theorem no_root (h : ∀ i ≤ d, 0 ≤ c i) (j : ∃ i ≤ d, 0 < c i)
    {x : ℝ} (hx : 0 < x) : 0 < eval d c x := by
  obtain ⟨i,hi,t⟩ := j
  apply sum_pos'
  · intro k hk
    exact mul_nonneg (h k (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),by positivity⟩

structure Single (d r : ℕ) (c : ℕ → ℝ) : Prop where
  start : c 0 < 0
  stop : 0 < c d
  split : 0 < r
  low : ∀ i ≤ d, i < r → c i ≤ 0
  high : ∀ i ≤ d, r ≤ i → 0 ≤ c i

namespace Single
variable (h : Single d r c)
include h

theorem exists_pos : ∃ x : ℝ, 0 < x ∧ eval d c x = 0 := by
  have w : Continuous (reverseScale d c) := by
    unfold reverseScale
    fun_prop
  have a : reverseScale d c 0 < 0 := by rw [reverse_first]; exact h.start
  have b : 0 < reverseScale d c 1 := by rw [reverse_last]; exact h.stop
  obtain ⟨t,ht,v⟩ := intermediate_value_Icc zero_le_one w.continuousOn ⟨a.le,b.le⟩
  have t0 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact a.ne v)
  have t1 : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; exact b.ne' v)
  rw [← substitution c t1] at v
  exact ⟨t/(1-t),div_pos t0 (sub_pos.mpr t1),
    (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ (sub_pos.mpr t1).ne')⟩

omit h in
private theorem cmp {x y : ℝ} (hx : 0 < x) (lt : x < y) {i j : ℕ} (e : i ≤ j) :
    x^j*y^i ≤ y^j*x^i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le e
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le lt.le s)
    (mul_nonneg (pow_nonneg hx.le i) (pow_nonneg (hx.le.trans lt.le) i))
  rw [pow_add,pow_add]
  convert b using 1 <;> ring

theorem compare {x y : ℝ} (hx : 0 < x) (lt : x < y) :
    y^r * eval d c x < x^r * eval d c y := by
  rw [← sub_pos,eval,eval,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_pos'
  · intro i hi
    have k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show x^r*(c i*y^i) - y^r*(c i*x^i) =
      c i*(x^r*y^i-y^r*x^i) by ring]
    by_cases w : i < r
    · exact mul_nonneg_of_nonpos_of_nonpos (h.low i k w) (sub_nonpos.mpr (cmp hx lt w.le))
    exact mul_nonneg (h.high i k (le_of_not_gt w)) (sub_nonneg.mpr (by
      simpa only [mul_comm] using cmp hx lt (le_of_not_gt w)))
  refine ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
  rw [pow_zero,pow_zero,mul_one,sub_pos]
  exact mul_lt_mul_of_neg_right (pow_lt_pow_left₀ lt hx.le h.split.ne') h.start

theorem unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : eval d c x = 0) (b : eval d c y = 0) : x = y := by
  rcases lt_trichotomy x y with t|t|t
  · have u := h.compare hx t
    simp [a,b] at u
  · exact t
  have u := h.compare hy t
  simp [a,b] at u

theorem simple {x : ℝ} (hx : 0 < x) (w : eval d c x = 0) :
    0 < deriv (eval d c) x := by
  have eq : deriv (eval d c) x = ∑ i ∈ range (d+1), c i*((i:ℝ)*x^(i-1)) := by
    exact (HasDerivAt.sum (A := fun (i : ℕ) (y : ℝ) => c i*y^i) (fun i _ =>
      (hasDerivAt_pow i x).const_mul (c i))).deriv
  have t : 0 < x*deriv (eval d c) x - (r:ℝ)*eval d c x := by
    rw [eq,eval,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_pos'
    · intro i hi
      have k := Nat.le_of_lt_succ (mem_range.mp hi)
      have e : x*(c i*((i:ℝ)*x^(i-1))) - (r:ℝ)*(c i*x^i) =
          ((i:ℝ)-r)*c i*x^i := by
        cases i with
        | zero => simp
        | succ i =>
          rw [Nat.succ_sub_one,pow_succ]
          ring
      rw [e]
      apply mul_nonneg _ (by positivity)
      by_cases d : i < r
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by exact_mod_cast d.le)) (h.low i k d)
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt d))
        (h.high i k (le_of_not_gt d))
    refine ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
    simp only [Nat.cast_zero,zero_mul,mul_zero,pow_zero,mul_one,zero_sub,neg_pos]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast h.split) h.start
  rw [w,mul_zero,sub_zero] at t
  exact pos_of_mul_pos_right t hx.le

end Single
end SmallCoupling.Sign
