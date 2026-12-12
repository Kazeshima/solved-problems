import SmallCoupling.Rows

/-! The extensive lower bound on every normalized state. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap
open scoped InnerProductSpace

theorem ac_cauchy (a b : Op V) (w : V) {r : ℝ} (hr : ac a b = r • (1 : Op V)) (hw : ‖w‖ = 1) :
    r^2 ≤ energy a w * energy b w := by
  have id : (⟪w, ac a b w⟫_ℂ).re = r := by
    rw [hr, smul_apply, one_apply, ← Complex.coe_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw]
    simp
  have h : |r| ≤ ‖star a w‖*‖b w‖ + ‖star b w‖*‖a w‖ := by
    rw [← id, ac, add_apply, mul_apply, mul_apply, inner_add_right, star_eq_adjoint,
      star_eq_adjoint, ← adjoint_inner_left a (b w) w, ← adjoint_inner_left b (a w) w]
    exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
  unfold energy
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  apply h2.trans
  nlinarith only [sq_nonneg (‖a w‖ * ‖b w‖ - ‖star a w‖ * ‖star b w‖)]

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def uniform : L.Bound true L.U 0 0 1 where
  piece := L.x
  eq := rfl
  scope _ := .atom center .x
  norm := L.norm_x
  nonneg := zero_le_one

def interaction : L.Bound true L.Q₀ 0 1 1 where
  piece := L.q
  eq := rfl
  scope _ := .mul (.mul (.atom center .x) (.atom (right (by decide)) .x)) (.atom center .edge)
  norm := L.norm_q
  nonneg := zero_le_one

omit [NeZero n] in
theorem diff_eq (i : ZMod n) : L.diff i =
    L.px i - L.px (i+1) + (L.ph (i+1) - L.ph (i-1)) := by
  simp only [diff, charge, add_sub_cancel_right]
  abel

omit [NeZero n] in
theorem diff_norm (i : ZMod n) : ‖L.diff i‖ ≤ 4 := by
  rw [L.diff_eq]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (L.norm_px _) (L.norm_px _)))
    ((norm_sub_le _ _).trans (add_le_add (L.norm_ph _) (L.norm_ph _)))).trans_eq (by norm_num))

omit [NeZero n] in
theorem local_diff (i : ZMod n) : L.Local (arc i 1 1) false (L.diff i) := by
  rw [L.diff_eq]
  have a : ∀ j ∈ arc i 1 1, L.Local (arc i 1 1) false (L.px j) :=
    fun _ hj => .mul (.atom hj .xd) (.atom hj .x)
  have b : ∀ j ∈ arc i 1 1, L.Local (arc i 1 1) false (L.ph j) :=
    fun _ hj => .mul (.atom hj .hd) (.atom hj .edge)
  exact ((a _ center).sub (a _ (right (by decide)))).add
    ((b _ (right (by decide))).sub (b _ (left (by decide))))

def contracting (g : ℝ) : L.Bound true (L.S g) 1 1 (|g|+4) where
  piece i := L.diff i * L.h i + g • star (L.x i)
  eq := by simp only [S, S₀, U, star_sum, Finset.sum_add_distrib, Finset.smul_sum]
  scope i := .add (.mul (L.local_diff i) (.atom center .edge)) (.smul g (.atom center .xd))
  norm i := by
    apply (norm_add_le _ _).trans
    rw [norm_smul g (star (L.x i)), Real.norm_eq_abs, star_norm, add_comm |g|]
    have h := (norm_mul_le _ _).trans
      (mul_le_mul (L.diff_norm i) (L.norm_h i) (norm_nonneg _) (by norm_num))
    simpa only [mul_one] using add_le_add h (mul_le_mul_of_nonneg_left (L.norm_x i) (abs_nonneg g))
  nonneg := by positivity

/-- Uniform in the length. The denominator comes from a radius-one support. -/
theorem lower (g : ℝ) (w : V) (hw : ‖w‖ = 1) :
    (n:ℝ)*g^4 / (10*(|g| + 4)^2) ≤ energy (L.Q g) w := by
  have h : energy (L.S g) w ≤ (n:ℝ) * (10*(|g|+4)^2) := by
    apply (energy_le _ _).trans
    rw [hw, one_pow, mul_one]
    apply (L.contracting g).ac_norm.trans_eq
    congr 1
    push_cast
    ring
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have e : 0 ≤ energy (L.Q g) w := by unfold energy; positivity
  apply (div_le_iff₀ (by positivity : 0 < 10*(|g|+4)^2)).mpr
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ((n:ℝ)*g^2)^2 := by ring
    _ ≤ _ := ac_cauchy (L.Q g) (L.S g) w (L.contraction g) hw
    _ ≤ _ := mul_le_mul_of_nonneg_left h e
    _ = _ := by ring

end Chain
end SmallCoupling
