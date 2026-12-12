import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Squared Fourier multipliers of periodic differences. Frequencies
1,…,n are represented by Fin n on a cycle of length n+1. -/

noncomputable section
namespace FiniteCoupling
open Real

def side (n : ℕ) : ℝ := ↑(n+1 : ℕ)

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_two {n : ℕ} (h : 0 < n) : 2 ≤ side n := by
  unfold side
  exact_mod_cast (show 2 ≤ n+1 by omega)

def chord {n : ℕ} (k : ℕ) (p : Fin n) : ℝ :=
  4 * sin ((p.val+1 : ℝ) * (k*π/side n)) ^ 2

theorem chord_nonneg {n k : ℕ} (p : Fin n) : 0 ≤ chord k p := by
  unfold chord
  positivity

theorem sin_floor {n : ℕ} (p : Fin n) :
    2 / side n ≤ sin ((p.val+1 : ℝ) * (π/side n)) := by
  let t := (p.val+1 : ℝ) * (π/side n)
  have hn := side_pos n
  have hp := pi_pos
  have h₁ : π/side n ≤ t := le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) p.val)])
  have h₂ : π/side n ≤ π - t := by
    have e : (p.val:ℝ) + 2 ≤ side n := by
      unfold side
      exact_mod_cast (show p.val + 2 ≤ n+1 by omega)
    unfold t
    field_simp
    apply div_le_div_of_nonneg_right _ hn.le
    linarith [mul_le_mul_of_nonneg_right e hp.le]
  have step (x : ℝ) (hx : π/side n ≤ x) (hb : x ≤ π/2) : 2/side n ≤ sin x := by
    calc
      2/side n = 2/π * (π/side n) := by field_simp
      _ ≤ 2/π * x := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ sin x := Real.mul_le_sin ((by positivity : 0 ≤ π/side n).trans hx) hb
  by_cases ht : t ≤ π/2
  · exact step t h₁ ht
  · rw [← sin_pi_sub t]
    exact step _ h₂ (by linarith)

theorem chord_floor {n : ℕ} (p : Fin n) : 16 / side n ^ 2 ≤ chord 1 p := by
  rw [chord,Nat.cast_one,one_mul]
  have hn := side_pos n
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2/side n) (sin_floor p) 2
  rw [div_pow] at ht
  rw [show (16:ℝ) = 4*2^2 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

private theorem telescopes (a : ℝ) (n : ℕ) :
    (2*n - ∑ j ∈ Finset.range n, 4*sin (j*a)^2) * sin a =
      sin (2*n*a-a) + sin a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have he : sin (2*((n:ℝ)+1)*a-a) - sin (2*n*a-a) =
        (2-4*sin (n*a)^2)*sin a := by
      rw [show 2*((n:ℝ)+1)*a-a = 2*(n*a)+a by ring,
        show 2*n*a-a = 2*(n*a)-a by ring,sin_add,sin_sub,cos_two_mul']
      linarith [congrArg (fun z : ℝ => z * sin a) (sin_sq_add_cos_sq (n*a))]
    linarith

theorem chord_sum {n k : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    ∑ p : Fin n, chord k p = 2 * side n := by
  let a := k*π/side n
  have hn := side_pos n
  have hp : (k : ℝ) < side n := by
    unfold side
    exact_mod_cast (show k < n+1 by omega)
  have ha : 0 < sin a := by
    apply sin_pos_of_pos_of_lt_pi (by unfold a; positivity)
    exact (div_lt_iff₀ hn).mpr (by nlinarith [mul_lt_mul_of_pos_right hp pi_pos])
  have h := telescopes a (n+1)
  have he : 2*(↑(n+1 : ℕ):ℝ)*a-a = k*(2*π)-a := by
    change 2*side n*a-a = _
    unfold a
    field_simp
    ring
  rw [he,sin_nat_mul_two_pi_sub,neg_add_cancel,Finset.sum_range_succ'] at h
  have hz := (mul_eq_zero.mp h).resolve_right ha.ne'
  rw [← Fin.sum_univ_eq_sum_range] at hz
  simp only [Nat.cast_zero,zero_mul,sin_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,Nat.cast_succ] at hz
  unfold chord side
  rw [Nat.cast_succ]
  unfold a side at hz
  rw [Nat.cast_succ] at hz
  exact (sub_eq_zero.mp hz).symm

end FiniteCoupling
