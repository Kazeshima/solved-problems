import Fracton.Chain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds for the periodic chain, and the resulting finite-size estimate. -/

noncomputable section
namespace Fracton

theorem α_bounds : 3 ≤ α ∧ α ≤ 4 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  unfold α
  constructor <;> nlinarith

theorem α_pos : 0 < α := by linarith [α_bounds.1]

private theorem ratio_mul (L : ℕ) (hL : 0 < L) (x K : ℝ)
    (hx : 0 ≤ x) (h : x ≤ α) (h1 : x ≤ K*α) : x^L ≤ K*α^L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [pow_succ,pow_succ,mul_comm (x^n),mul_comm (α^n),← mul_assoc]
  exact mul_le_mul h1 (pow_le_pow_left₀ hx h n) (by positivity) (hx.trans h1)

theorem periodic_bounds {L : ℕ} (hL : 0 < L) :
    α^L / 2 ≤ periodic L ∧ periodic L ≤ 2*α^L := by
  have ha := α_bounds.1
  have hp := α_pos
  by_cases h : L = 1
  · rw [h]
    have hb : β = 2-α := by unfold α β; ring
    norm_num [periodic,hb]
    constructor <;> linarith [α_bounds.2]
  have hb : |β| ≤ (1/2)*α := by
    have e : β = 2-α := by unfold α β; ring
    rw [e,abs_of_nonpos (by linarith)]
    linarith [α_bounds.2]
  have hβ := ratio_mul L hL |β| (1/2) (abs_nonneg _) (by linarith) hb
  rw [← abs_pow] at hβ
  obtain ⟨hb1,hb2⟩ := abs_le.mp hβ
  have ht := ratio_mul L hL 2 (2/3) (by norm_num) (by linarith) (by linarith)
  have h4 : 4 ≤ (2:ℝ)^L := by
    calc 4 = (2:ℝ)^2 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : |(-1:ℝ)^L| ≤ 1 := by rw [abs_pow,abs_neg,abs_one, one_pow]
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  unfold periodic
  constructor <;> linarith [pow_pos hp L]

/-- The lower and upper lattices obtained from the two changes on generators. -/
def Comparison (G : ℝ) (L t r : ℕ) : Prop :=
  periodic L ^ t ≤ G ∧ G ≤ periodic L ^ r * (4^L)^(t-r)

theorem periodic_pos {L : ℕ} (hL : 0 < L) : 0 < periodic L :=
  (half_pos (pow_pos α_pos L)).trans_le (periodic_bounds hL).1

theorem finite_estimate {L t r : ℕ} {G : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hr : r ≤ t) (h : Comparison G L t r) :
    |Real.log G / ((L : ℝ)*t) - Real.log α| ≤
      Real.log 2 / L + (1 - (r:ℝ)/t)*Real.log (4/α) := by
  have ha := α_pos
  have hp := periodic_pos hL
  have hg := (pow_pos hp t).trans_le h.1
  have h1 := Real.log_le_log (pow_pos hp t) h.1
  have h2 := Real.log_le_log hg h.2
  rw [Real.log_pow] at h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Nat.cast_sub hr] at h2
  have h3 := Real.log_le_log (half_pos (pow_pos ha L)) (periodic_bounds hL).1
  have h4 := Real.log_le_log hp (periodic_bounds hL).2
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h3
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h4
  have hsub : 0 ≤ (t:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr)
  have hlo := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) t)
  have hup := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) r)
  have hdiff := mul_nonneg hsub (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hs := mul_nonneg (mul_nonneg hsub (Nat.cast_nonneg (α := ℝ) L))
    (sub_nonneg.mpr (Real.log_le_log ha α_bounds.2))
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [Real.log_div (by norm_num) ha.ne',abs_le]
  constructor <;> field_simp <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> linarith

end Fracton
