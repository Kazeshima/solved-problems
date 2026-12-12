import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Finite-order inequalities for formal series in the high-field variable
w = sech² h. The Euler derivative is used so that no truncation order is lost.
-/
noncomputable section
namespace Ising
open PowerSeries

abbrev S := PowerSeries ℝ
abbrev W : S := X
abbrev c : ℝ →+* S := C ℝ
abbrev ct : S →+* ℝ := constantCoeff ℝ
abbrev atN (n : ℕ) := coeff ℝ n

/-- Nonnegative through degree k, inclusive. -/
def Good (k : ℕ) (f : S) : Prop := ∀ n : ℕ, n ≤ k → 0 ≤ atN n f

variable {k j : ℕ} {f g : S}
theorem Good.down (hf : Good k f) (h : j ≤ k) : Good j f :=
  fun i hi => hf i (hi.trans h)
theorem Good.add (hf : Good k f) (hg : Good k g) : Good k (f + g) := by
  intro i hi
  rw [map_add]
  exact add_nonneg (hf i hi) (hg i hi)
theorem Good.sub_chain (h : Good k (f-g)) {e : S} (h' : Good k (g-e)) : Good k (f-e) := by
  simpa only [sub_add_sub_cancel] using h.add h'
theorem Good.zero : Good k 0 := by intro n _; simp
theorem Good.one : Good k 1 := by
  intro n _
  simp only [atN, coeff_one]
  split <;> simp
theorem Good.const {a : ℝ} (ha : 0 ≤ a) : Good k (c a) := by
  intro n _
  cases n with
  | zero => simpa [atN, c] using ha
  | succ n => simp [atN, c, coeff_ne_zero_C]
theorem Good.mul (hf : Good k f) (hg : Good k g) : Good k (f * g) := by
  intro n hn
  rw [atN, coeff_mul]
  refine Finset.sum_nonneg fun ab hab => ?_
  have eq := Finset.mem_antidiagonal.mp hab
  exact mul_nonneg (hf _ (by omega)) (hg _ (by omega))
theorem Good.sum {α : Type*} (A : Finset α) {fs : α → S} (h : ∀ i ∈ A, Good k (fs i)) :
    Good k (∑ i ∈ A, fs i) := by
  intro n hn
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => h i hi n hn
theorem Good.shift (hf : Good k f) : Good (k+1) (W * f) := by
  intro n hn
  cases n with
  | zero => simp [atN, W]
  | succ n => rw [atN, W, coeff_succ_X_mul]; exact hf n (by omega)
theorem Good.X : Good k W := by
  simpa using (Good.shift (k := k) Good.one).down (j := k) (by omega)

def E (f : S) : S := 2 * W * (derivative ℝ) f
theorem E_mul (f g : S) : E (f*g) = f * E g + E f * g := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring
theorem E_add (f g : S) : E (f+g) = E f + E g := by simp [E, mul_add]
theorem E_sub (f g : S) : E (f-g) = E f - E g := by simp [E, mul_sub]
theorem E_const (a : ℝ) : E (c a) = 0 := by simp [E, c]
theorem E_sum {α : Type*} (A : Finset α) (fs : α → S) :
    E (∑ i ∈ A, fs i) = ∑ i ∈ A, E (fs i) := by
  simp only [E, map_sum, Finset.mul_sum]
theorem E_inv (f : S) : E (f⁻¹) = -(f⁻¹)^2 * E f := by
  simp only [E, derivative_inv']
  ring
theorem E_coeff (n : ℕ) (f : S) : atN n (E f) = 2 * (n : ℝ) * atN n f := by
  change coeff ℝ n _ = _
  rw [E, two_mul, add_mul, map_add]
  cases n with
  | zero => simp [W]
  | succ n => rw [W,coeff_succ_X_mul, coeff_derivative]; push_cast; dsimp [atN]; ring

/-- A nonnegative logarithmic derivative with zero constant term recovers
the signs of f itself. This only uses coefficients up to the requested order. -/
theorem good_of_E (h : E f = f*g) (hf : 0 ≤ ct f) (hg : ct g = 0) (hx : Good k g) :
    Good k f := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simpa only [atN, coeff_zero_eq_constantCoeff_apply] using hf
    have hp : 0 ≤ 2 * (n : ℝ) * atN n f := by
      rw [← E_coeff, h, atN, coeff_mul]
      refine Finset.sum_nonneg fun ab hab => ?_
      have eq := Finset.mem_antidiagonal.mp hab
      by_cases h0 : ab.2 = 0
      · rw [h0, coeff_zero_eq_constantCoeff_apply, show constantCoeff ℝ g = 0 from hg]
        simp
      exact mul_nonneg (ih ab.1 (by omega) (by omega)) (hx _ (by omega))
    exact nonneg_of_mul_nonneg_right hp (by positivity)

/-- The branch of sqrt(1-w) with constant term one, i.e. tanh h. -/
def s : S := rescale (-1 : ℝ) (binomialSeries ℝ (1/2 : ℝ))

@[simp] theorem ct_s : ct s = 1 := by
  rw [ct, ← coeff_zero_eq_constantCoeff_apply, s, coeff_rescale, binomialSeries_coeff]
  simp

private theorem binom_one : binomialSeries ℝ (1:ℝ) = 1 + (X : S) := by
  ext n
  rw [binomialSeries_coeff, ← Nat.cast_one (R:=ℝ), Ring.choose_natCast,
      smul_eq_mul, Nat.cast_one, mul_one, map_add, coeff_one, coeff_X]
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < n+2)]

theorem s_sq : s*s = 1-W := by
  rw [s, ← map_mul, ← binomialSeries_add, show (1/2:ℝ)+1/2=1 by norm_num,
    binom_one, map_add, map_one, rescale_X, map_neg, map_one]
  rw [neg_one_mul, sub_eq_add_neg]
@[simp] theorem s_inv : s * s⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [show constantCoeff ℝ s = 1 from ct_s]; exact one_ne_zero)
@[simp] theorem inv_s : s⁻¹ * s = 1 := by rw [mul_comm, s_inv]
theorem E_s : E s = - W * s⁻¹ := by
  have eq := congrArg E s_sq
  rw [E_mul, E_sub] at eq
  have h : s * E s = - W := by
    have h₁ : E 1 = 0 := by simp [E]
    have h₂ : E W = 2 * W := by simp [E, W]
    rw [h₁, h₂] at eq
    have hn : (2 : S) ≠ 0 := by
      intro hzero
      rw [show (2 : S) = 1+1 by ring] at hzero
      have := congrArg ct hzero
      rw [map_add, map_one, map_zero] at this
      norm_num at this
    apply mul_left_cancel₀ hn
    linear_combination eq
  calc
    _ = s * E s * s⁻¹ := by rw [mul_right_comm,s_inv,one_mul]
    _ = _ := by rw [h]
end Ising
