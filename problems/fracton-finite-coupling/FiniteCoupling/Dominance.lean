import FiniteCoupling.Basic
import Mathlib.Tactic.Ring

/-! Exact positive definiteness from a strict diagonal-dominance check on
an integer congruence, including a one-sided dyadic rounding error. -/

noncomputable section
namespace FiniteCoupling.Certificate
open Finset

def Pos {V : Type} [Zero V] (f : V → ℝ) : Prop := ∀ x, x ≠ 0 → 0 < f x

theorem congruence {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : V → ℝ} (hf : f 0 = 0) (P : V →ₗ[ℝ] V) (hp : Pos (fun x => f (P x))) :
    Pos f := by
  have hi : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have h : 0 < f (P x) := hp x hn
    rw [hx,hf] at h
    exact lt_irrefl _ h
  intro x hx
  obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp hi x
  exact hp _ (fun h => hx (by rw [h,map_zero]))

variable {ι : Type} [Fintype ι]

def quad (A : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i, ∑ j, A i j * x i * x j

def Check (A : ι → ι → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ i, ∑ j, |A i j| < 2 * A i i

theorem term (a x y : ℝ) : 0 ≤ 2*(a*x*y) + |a| * x^2 + |a| * y^2 := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_neg (not_le.mp h)]
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp h).le) (sq_nonneg (x-y))]

theorem Check.pos {A : ι → ι → ℝ} (h : Check A) : Pos (quad A) := by
  classical
  intro x hx
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  have ht (i j : ι) :
      (if j = i then 4*(A i i*x i^2) else 0) ≤
        2*(A i j*x i*x j) + |A i j| * x i^2 + |A i j| * x j^2 := by
    by_cases hij : j = i
    · subst j
      rw [if_pos rfl]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (A i i)) (sq_nonneg (x i))]
    · rw [if_neg hij]
      exact term _ _ _
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => ht i j))
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at hs
  have he : (∑ i, ∑ j, |A i j| * x j^2) = ∑ i, ∑ j, |A i j| * x i^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.1 j i]
  rw [he] at hs
  have hh : (∑ i, ∑ j, |A i j| * x i^2) < 2*∑ i, A i i*x i^2 := by
    rw [mul_sum]
    simp only [← sum_mul,← mul_assoc]
    apply sum_lt_sum
    · exact fun i _ => mul_le_mul_of_nonneg_right (h.2 i).le (sq_nonneg _)
    · exact ⟨k,mem_univ _,mul_lt_mul_of_pos_right (h.2 k) (sq_pos_of_ne_zero hk)⟩
  unfold quad
  linarith

end FiniteCoupling.Certificate
