import MaximizerStructure.Four

/-!
Precisely the two orderings of (1,3) attain equality at the
largest uniform shift.
-/

open StableMatching
noncomputable section

namespace StateMaximum

private theorem strict_aux {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) (hr : c < 51/40)
    (hm : (1600 : ℝ) * ((maximum a : ℝ) * maximum b) +
        2040 * ((maximum a : ℝ) + maximum b) + 561 ≤ 1600 * maximum (a+b)) :
    ((maximum a : ℝ) + c) * ((maximum b : ℝ) + c) < (maximum (a+b) : ℝ) + c := by
  have hp : (0 : ℝ) < (maximum a : ℝ) + maximum b + 51/40 + c - 1 := by
    have hu : (0 : ℝ) ≤ maximum a := Nat.cast_nonneg _
    have hv : (0 : ℝ) ≤ maximum b := Nat.cast_nonneg _
    linarith
  nlinarith only [hm,mul_pos (sub_pos.mpr hr) hp]

theorem shift_tight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 4 ≤ a+b) :
    let c := Real.sqrt 86 - 8
    ((maximum a : ℝ) + c) * ((maximum b : ℝ) + c) = (maximum (a+b) : ℝ) + c ↔
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  let c := Real.sqrt 86 - 8
  have hsq : (Real.sqrt 86)^2 = 86 := Real.sq_sqrt (by norm_num)
  have hc : 0 ≤ c := by unfold c; nlinarith [Real.sqrt_nonneg (86 : ℝ)]
  have he : c^2 + 16*c = 22 := by unfold c; nlinarith
  constructor
  · intro h
    change ((maximum a : ℝ) + c) * ((maximum b : ℝ) + c) = (maximum (a+b) : ℝ) + c at h
    refine by_contra fun hn => ?_
    have h13 := (not_or.mp hn).1
    have h31 := (not_or.mp hn).2
    have hm : (1600 : ℝ) * ((maximum a : ℝ) * maximum b) +
        2040 * ((maximum a : ℝ) + maximum b) + 561 ≤ 1600 * maximum (a+b) := by
      exact_mod_cast rational_other ha hb hs h13 h31
    have hr : c < 51/40 := by nlinarith
    exact (strict_aux hc hr hm).ne h
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      norm_num [M_one,exact_three,exact_four] <;> nlinarith

end StateMaximum
