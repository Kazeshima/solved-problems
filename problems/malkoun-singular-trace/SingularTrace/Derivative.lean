import SingularTrace.Elementary
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Derivative of the elementary symmetric polynomial along a line -/

namespace SingularTrace
noncomputable section

open Finset
namespace Coeff

variable {ι : Type*} [DecidableEq ι]

/-- Interpolate from g to f coordinate by coordinate along the same segment. -/
def path (f g : ι → ℝ) (t : ℝ) (i : ι) := g i + t * (f i - g i)

theorem slope (f g : ι → ℝ) (s : Finset ι) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => elt s (k+1) (path f g r))
      (∑ i ∈ s, (f i - g i) * elt (s.erase i) k (path f g t)) t := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [elt] using hasDerivAt_const (x := t) (0 : ℝ)
  | @insert i s hi ih =>
    have dh : HasDerivAt (fun r => path f g r i) (f i - g i) t := by
      simpa only [path,one_mul] using
        (((hasDerivAt_id' t).mul_const (f i - g i)).const_add (g i))
    simp only [elt_insert hi, sum_insert hi, erase_insert hi]
    have di (j : ι) (hj : j ∈ s) : (insert i s).erase j = insert i (s.erase j) :=
      erase_insert_of_ne (by rintro rfl; exact hi hj)
    cases k with
    | zero =>
      simp only [elt_zero, mul_one]
      simpa only [elt_zero,mul_one,add_comm] using (ih 0).add dh
    | succ k =>
      have ds := (ih (k+1)).add (dh.mul (ih k))
      refine ds.congr_deriv ?_
      have e : (∑ j ∈ s, (f j - g j) * elt ((insert i s).erase j) (k+1) (path f g t)) =
          (∑ j ∈ s, (f j - g j) * elt (s.erase j) (k+1) (path f g t)) +
          path f g t i * ∑ j ∈ s, (f j - g j) * elt (s.erase j) k (path f g t) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [di j hj, elt_insert (show i ∉ s.erase j from fun h => hi (mem_of_mem_erase h))]
        ring
      rw [e]
      ring

end Coeff
end
end SingularTrace
