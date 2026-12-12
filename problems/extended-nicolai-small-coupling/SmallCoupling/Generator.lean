import SmallCoupling.Weight
import SmallCoupling.Rows

/-! A local skew-adjoint dressing generator. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def liftAt (i : ZMod n) := (star (L.q i) + star (L.q (i-1))) * L.weight i * L.x i

def generator := ∑ i, (star (L.liftAt i) - L.liftAt i)

theorem skew : star L.generator = -L.generator := by
  simp only [generator, star_sum, star_sub, star_star, ← Finset.sum_neg_distrib, neg_sub]

omit [NeZero n] in
theorem liftNorm (i : ZMod n) : ‖L.liftAt i‖ ≤ 2 := by
  have b : ‖star (L.q i) + star (L.q (i-1))‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [star_norm, star_norm]
    linarith [L.norm_q i, L.norm_q (i-1)]
  rw [liftAt, mul_assoc]
  have z := norm_prod (L.weight_norm i) (L.norm_x i)
  exact (norm_mul_le _ _).trans ((mul_le_mul b z (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

omit [NeZero n] in
theorem local_lift (i : ZMod n) : L.Local (arc i 1 1) false (L.liftAt i) := by
  have q : ∀ j ∈ arc i 1 1, j+1 ∈ arc i 1 1 → L.Local (arc i 1 1) true (L.q j) :=
    fun _ hj hk => .mul (.mul (.atom hj .x) (.atom hk .x)) (.atom hj .edge)
  have a := (q i center (right (by decide))).adj
  have b := (q (i-1) (left (by decide)) (by rw [sub_add_cancel]; exact center)).adj
  exact ((a.add b).mul (L.local_weight i)).mul (.atom center .x)

def generatorBound : L.Bound false L.generator 1 1 4 where
  piece i := star (L.liftAt i) - L.liftAt i
  eq := rfl
  scope i := (L.local_lift i).adj.sub (L.local_lift i)
  norm i := by
    apply (norm_sub_le _ _).trans
    rw [star_norm]
    linarith [L.liftNorm i]
  nonneg := by norm_num

omit [NeZero n] in
theorem adj_lift {s : Finset (ZMod n)} {w : V} (h : w ∈ L.cell s) (i : ZMod n) :
    star (L.liftAt i) w = 0 := by
  have z (j : ZMod n) : L.q j w = 0 := by rw [q, mul_apply, h.1, map_zero]
  rw [liftAt, star_mul, star_mul, star_add, star_star, star_star, mul_apply,
    mul_apply, add_apply, z, z, add_zero, map_zero, map_zero]

theorem generator_cell {s : Finset (ZMod n)} {w : V} (h : w ∈ L.cell s) :
    L.generator w = -∑ i, L.liftAt i w := by
  simp only [generator, sum_apply, sub_apply, L.adj_lift h, zero_sub, Finset.sum_neg_distrib]

end Chain
end SmallCoupling
