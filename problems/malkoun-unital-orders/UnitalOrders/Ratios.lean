import SingularTrace.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A harmonic-mean identity for successive elementary symmetric sums -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
theorem elt_pos {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < elt s k x :=
  sum_pos (fun _ _ => prod_pos fun i _ => hx i) (powersetCard_nonempty.mpr hk)

theorem elt_hom (s : Finset ι) (k : ℕ) (r : ℝ) (x : ι → ℝ) :
    elt s k (fun i => r * x i) = r^k * elt s k x := by
  rw [elt, elt, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]

theorem path_repr (x y : ι → ℝ) (t : ℝ) (i : ι) :
    path y x t i = (1-t) * x i + t * y i := by
  unfold path
  ring

theorem path_pos {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) : 0 < path y x t i := by
  rw [path_repr]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; simpa using hx i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hx i).le) (mul_pos h (hy i))

variable [DecidableEq ι]

theorem euler (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (∑ i ∈ s, x i * elt (s.erase i) k x) = (↑(k+1 : ℕ) : ℝ) * elt s (k+1) x := by
  have v := SingularTrace.Coeff.slope (fun i => x i + x i) x s k 0
  have e (r : ℝ) : path (fun i => x i + x i) x r = fun i => (1+r)*x i := by
    funext i
    unfold path
    ring
  simp only [e, elt_hom,add_zero,one_mul,one_pow,add_sub_cancel_right] at v
  have w := (((hasDerivAt_id' (0:ℝ)).const_add 1).pow (k+1)).mul_const (elt s (k+1) x)
  simpa only [add_zero,one_pow,mul_one] using v.unique w

def ratio (s : Finset ι) (k : ℕ) (x : ι → ℝ) := elt s (k+1) x / elt s k x

def parallel (a b : ℝ) := a * b / (a + b)

theorem ratio_formula {s : Finset ι} {k : ℕ} (hk : k+2 ≤ s.card) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    (↑(k+2 : ℕ) : ℝ) * ratio s (k+1) x =
      ∑ i ∈ s, parallel (x i) (ratio (s.erase i) k x) := by
  unfold ratio
  rw [← mul_div_assoc, ← euler, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h : elt s (k+1) x = elt (s.erase i) (k+1) x + x i * elt (s.erase i) k x := by
    rw [← elt_insert (not_mem_erase _ _),insert_erase hi]
  have z := elt_pos (s := s.erase i) (k := k) (by rw [card_erase_of_mem hi]; omega) hx
  have v := elt_pos (s := s.erase i) (k := k+1) (by rw [card_erase_of_mem hi]; omega) hx
  rw [h,parallel]
  have hxi := hx i
  field_simp
  ring

end
end UnitalOrders
