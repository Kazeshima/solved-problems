import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counterexamples to Masoumi's Conjecture 3 for every length ≥ 8

The order matters. The word is U V U D^k, with k = m - 3. The trace of the
ordered product is real in these examples, even though U and V do not commute.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Suranyi

noncomputable section

/-- Left side minus right side. Linearity puts the sum of traces inside the trace.
Taking the real part everywhere is immaterial for the two Hermitian power sums
and for the trace of their product. -/
def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List (Matrix ι ι ℂ)) : ℝ :=
  let m := L.length
  (((m : ℂ) - 1) * (L.map (· ^ m)).sum.trace + (m : ℂ) * L.prod.trace -
    (L.sum * (L.map (· ^ (m - 1))).sum).trace).re

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def U : Mat := !![50, 10; 10, 2]
def V : Mat := !![36, -18; -18, 9]
def D : Mat := !![53, 0; 0, 27]

def word (k : ℕ) : List Mat := U :: V :: U :: List.replicate k D

private theorem U_psd : U.PosSemidef := by
  let B : Mat := !![5, 1; 5, 1]
  have h : Bᴴ * B = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, U, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat]
  exact h ▸ posSemidef_conjTranspose_mul_self B

private theorem V_psd : V.PosSemidef := by
  let B : Mat := !![6, -3; 0, 0]
  have h : Bᴴ * B = V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, V, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat]
  exact h ▸ posSemidef_conjTranspose_mul_self B

private theorem D_psd : D.PosSemidef := by
  have h : D = diagonal ![(53 : ℂ), 27] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal_apply]
  rw [h, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]

theorem word_psd (k : ℕ) : ∀ A ∈ word k, A.PosSemidef := by
  intro A h
  simp [word, List.mem_replicate] at h
  rcases h with rfl | rfl | rfl | ⟨_, rfl⟩
  · exact U_psd
  · exact V_psd
  · exact U_psd
  · exact D_psd

private theorem rankOne_power (A : Mat) (a : ℂ) (h : A * A = a • A) (i : ℕ) :
    A ^ (i + 1) = a ^ i • A := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ A, ih, smul_mul_assoc, h, smul_smul, pow_succ]

private theorem U_power (i : ℕ) : U ^ (i + 1) = (52 : ℂ) ^ i • U := by
  apply rankOne_power
  ext j l
  fin_cases j <;> fin_cases l <;>
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]

private theorem V_power (i : ℕ) : V ^ (i + 1) = (45 : ℂ) ^ i • V := by
  apply rankOne_power
  ext j l
  fin_cases j <;> fin_cases l <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_two]

private theorem D_power (i : ℕ) : D ^ i = !![(53 : ℂ) ^ i, 0; 0, (27 : ℂ) ^ i] := by
  induction i with
  | zero => simp [Matrix.one_fin_two]
  | succ i ih => rw [pow_succ, ih, D, Matrix.mul_fin_two]; simp [pow_succ]

/-- Four exponential terms suffice for the entire family. -/
def closed (k : ℕ) : ℝ :=
  (218700 - 11370 * (k : ℝ)) * 53 ^ k + (32805 * k + 8748) * 27 ^ k -
    2916 * 52 ^ (k + 1) - (126 * k + 891) * 45 ^ (k + 1)

set_option maxHeartbeats 1500000 in
theorem gap_word (k : ℕ) : gap (word k) = closed k := by
  have hl : (word k).length = k + 3 := by simp [word]
  unfold gap
  simp only [hl, show k + 3 - 1 = k + 2 by omega]
  simp only [word, List.map_cons,
    List.map_replicate, List.sum_cons, List.prod_cons, List.sum_replicate, List.prod_replicate,
    D_power]
  rw [U_power (k + 2), V_power (k + 2), U_power (k + 1), V_power (k + 1)]
  conv_rhs => rw [← Complex.ofReal_re (closed k)]
  congr 1
  simp only [closed, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num [U, V, D, pow_succ, nsmul_eq_mul]
  ring

private theorem tail (k : ℕ) (hk : 5 ≤ k) :
    (1008 * (k : ℝ) + 1458) * 45 ^ (k + 1) ≤ 6498 * 53 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : (1008 * ((n : ℝ) + 1) + 1458) * 45 ≤ 53 * (1008 * n + 1458) := by
      linarith
    push_cast
    rw [pow_succ _ (n + 1), pow_succ (53 : ℝ) (n + 1)]
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (45 : ℝ) ^ (n + 1) by positivity)]

theorem closed_neg (k : ℕ) (hk : 5 ≤ k) : closed k < 0 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [closed]
  | succ n hn ih =>
    have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have c : (32805 * ((n : ℝ) + 1) + 8748) * 27 ≤ 53 * (32805 * n + 8748) := by
      linarith
    have a := mul_le_mul_of_nonneg_right c (show 0 ≤ (27 : ℝ) ^ n by positivity)
    have b : (52 : ℝ) ^ (n + 1) ≤ 53 ^ (n + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have d := tail n hn
    have p : 0 < (53 : ℝ) ^ (n + 1) := by positivity
    unfold closed at *
    push_cast
    simp only [pow_succ] at *
    linarith only [a, b, d, p, ih]

theorem eight_exact : gap (word 5) = -117081044688 := by
  rw [gap_word]
  norm_num [closed]

/-- Every length from eight on violates the proposed universal inequality,
already for real symmetric matrices of order two embedded in complex matrices. -/
theorem counterexample (m : ℕ) (hm : 8 ≤ m) :
    ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ),
      L.length = m ∧ (∀ A ∈ L, A.PosSemidef) ∧ gap L < 0 := by
  refine ⟨word (m - 3), ?_, word_psd _, ?_⟩
  · simp [word]; omega
  · rw [gap_word]
    exact closed_neg _ (by omega)

end
end TraceSchur.Suranyi
