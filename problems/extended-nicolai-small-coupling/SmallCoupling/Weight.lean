import SmallCoupling.Corner
import SmallCoupling.Local
import SmallCoupling.Arc

/-! The local inverse weight is one or one half on a newly forbidden string. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

theorem proj_norm {a : Op V} (ha : star a = a) (hm : a*a = a) : ‖a‖ ≤ 1 := by
  have t := CStarRing.norm_star_mul_self (x := a)
  rw [ha, hm] at t
  nlinarith

theorem proj_half {a : Op V} (ha : star a = a) (hm : a*a = a) :
    ‖(1 : Op V) - (1/2:ℝ) • a‖ ≤ 1 := by
  have h : ‖1-a‖ ≤ 1 := by
    refine proj_norm ?_ ?_
    · rw [star_sub,star_one,ha]
    · rw [sub_mul, one_mul, mul_sub, mul_one, hm, sub_self, sub_zero]
  have z : ‖(1 : Op V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have e : (1 : Op V) - (1/2:ℝ) • a = (1/2:ℝ) • (1 + (1-a)) := by module
  rw [e, norm_smul (1/2:ℝ) ((1 : Op V) + (1-a)), Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith [norm_add_le (1 : Op V) (1-a)]

namespace Chain

variable {n : ℕ} (L : Chain n V)

theorem hole_adjoint (i : ZMod n) : star (L.hole i) = L.hole i := by
  rw [hole, star_mul, star_star]

theorem hole_idem (i : ZMod n) : L.hole i * L.hole i = L.hole i := by
  ext w
  rw [mul_apply, show L.hole i w = L.x i (star (L.x i) w) from rfl, L.xdx]

theorem hole_comm (i j : ZMod n) : L.hole i * L.hole j = L.hole j * L.hole i := by
  by_cases e : i = j
  · rw [e]
  ext w
  change L.hole i (L.x j (star (L.x j) w)) = L.x j (star (L.x j) (L.hole i w))
  rw [L.hole_cross e, L.hole_cross_adj e]

def weight (i : ZMod n) : Op V := 1 - (1/2:ℝ) • (L.hole (i-1)*L.hole (i+1))

theorem weight_norm (i : ZMod n) : ‖L.weight i‖ ≤ 1 := by
  apply proj_half
  · rw [star_mul, L.hole_adjoint, L.hole_adjoint, L.hole_comm]
  rw [mul_assoc, ← mul_assoc (L.hole (i+1)), L.hole_comm (i+1) (i-1),
    mul_assoc (L.hole (i-1)), L.hole_idem, ← mul_assoc, L.hole_idem]

theorem local_weight (i : ZMod n) : L.Local (arc i 1 1) false (L.weight i) := by
  have h : ∀ j ∈ arc i 1 1, L.Local (arc i 1 1) false (L.hole j) :=
    fun _ hj => .mul (.atom hj .x) (.atom hj .xd)
  exact Local.one.sub (.smul _ ((h _ (left (by decide))).mul (h _ (right (by decide)))))

theorem weight_cell {s : Finset (ZMod n)} {w : V} (h : w ∈ L.cell s) (i : ZMod n) :
    L.weight i w = if i-1 ∈ s ∧ i+1 ∈ s then (1/2:ℝ) • w else w := by
  rw [weight, sub_apply, one_apply, smul_apply, mul_apply, h.2]
  by_cases a : i+1 ∈ s
  · rw [if_pos a, h.2]
    by_cases b : i-1 ∈ s
    · simp only [a,b,if_true,and_self]
      module
    simp [b]
  simp [a]

end Chain
end SmallCoupling
