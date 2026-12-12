import TraceSchur.Basic
import Mathlib.Tactic.FinCases

/-! # A single rational triple works against every integer exponent ≥ 5 -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Higher
noncomputable section

abbrev M := Mat (Fin 2)
def A : M := !![1, 0; 0, 1 / 8]
def B : M := !![262144 / 262145, -512 / 262145; -512 / 262145, 1 / 262145]
def C : M := !![1 / 40, 1 / 20; 1 / 20, 1 / 10]

theorem A_psd : A.PosSemidef := by
  have h : A = diagonal ![(1 : ℂ), 1 / 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal_apply]
  rw [h, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]

theorem B_psd : B.PosSemidef := by
  have h : Bᴴ * B = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat]
  exact h ▸ posSemidef_conjTranspose_mul_self B

theorem C_psd : C.PosSemidef := by
  let D : M := !![3 / 20, 6 / 20; 1 / 20, 2 / 20]
  have h : Dᴴ * D = C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, D, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat]
  exact h ▸ posSemidef_conjTranspose_mul_self D

private theorem A_pow (n : ℕ) :
    A ^ n = !![(1 : ℂ), 0; 0, (1 / 8 : ℂ) ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, A, Matrix.mul_fin_two]; simp [pow_succ]

private theorem B_pow (n : ℕ) : B ^ (n + 1) = B := by
  have h : B * B = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, h]

private theorem C_pow (n : ℕ) : C ^ (n + 1) = (1 / 8 : ℂ) ^ n • C := by
  have h : C * C = (1 / 8 : ℂ) • C := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_two]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ C, ih, smul_mul_assoc, h, smul_smul, pow_succ]

set_option maxHeartbeats 1500000 in
theorem evaluate (n : ℕ) :
    tr (schur (n + 5) A B C) = (-230 + 6520825 / 32768 * (1 / 8 : ℝ) ^ n) / 41943200 := by
  simp only [tr, schur, A_pow, B_pow (n + 4), C_pow (n + 4)]
  conv_rhs => rw [← Complex.ofReal_re ((-230 + 6520825 / 32768 * (1 / 8 : ℝ) ^ n) / 41943200)]
  congr 1
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num [A, B, C, pow_add]
  ring

/-- The order-two matrices are independent of k. -/
theorem fixed_counterexample :
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
      ∀ k : ℕ, 5 ≤ k → tr (schur k A B C) < 0 := by
  refine ⟨A_psd, B_psd, C_psd, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, evaluate]
  linarith only [pow_le_one₀ (show (0 : ℝ) ≤ 1 / 8 by norm_num) (by norm_num) (n := n)]

end
end TraceSchur.Higher
