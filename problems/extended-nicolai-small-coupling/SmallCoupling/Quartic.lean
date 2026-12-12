import SmallCoupling.Correction
import SmallCoupling.Dressing

/-! Two-sided estimates for all periodic lengths and couplings. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

theorem first_cancel {m : ℤ} {w : V} (h : w ∈ L.parity m)
    (hu : L.U w ∈ (L.parity (-m))ᗮ) (h1 : (1 : ZMod n) ≠ 0) :
    (L.U + comm L.Q₀ L.generator) w = 0 := by
  let v := (L.U + L.Q₀ * L.generator) w
  have hv : v ∈ L.parity (-m) := L.generator_parity h h1
  have e : ⟪v,L.U w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hu v hv
  have d : ⟪v,L.Q₀ (L.generator w)⟫_ℂ = 0 := by
    rw [← adjoint_inner_left, ← star_eq_adjoint, (L.parity_Q₀ hv).2, inner_zero_left]
  have z : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪v, (L.U + L.Q₀ * L.generator) w⟫_ℂ = 0
    rw [add_apply, mul_apply, inner_add_right, e, d, add_zero]
  rw [comm, add_apply, sub_apply, mul_apply, mul_apply, (L.parity_Q₀ h).1, map_zero, sub_zero]
  exact z

theorem first_cancel_adj {m : ℤ} {w : V} (h : w ∈ L.parity m)
    (hu : star L.U w = 0) (h1 : (1 : ZMod n) ≠ 0) :
    star (L.U + comm L.Q₀ L.generator) w = 0 := by
  rw [comm, star_add, star_sub, star_mul, star_mul, L.skew, add_apply, sub_apply, hu,
    mul_apply, mul_apply, (L.parity_Q₀ h).2, map_zero, neg_apply, map_neg, L.adj_generator h h1]
  simp

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem trial (h1 : (1 : ZMod n) ≠ 0) : Nonempty L.Trial := by
  obtain ⟨m,w,hw,h,hu,hp⟩ := L.seed
  obtain ⟨x,y⟩ := L.parity_Q₀ h
  exact ⟨⟨L.generator,w,hw,L.skew,L.generatorBound,x,y,
    L.first_cancel h hp h1,L.first_cancel_adj h hu h1⟩⟩

/-- Uniform in every chain with at least two cells, including the ring of four sites. -/
theorem upper (hn : 2 ≤ n) (g : ℝ) :
    ∃ v, ‖v‖ = 1 ∧ energy (L.Q g) v ≤ 83000000 * n * g^4 := by
  letI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨t⟩ := L.trial one_ne_zero
  exact t.upper g

theorem quartic (hn : 2 ≤ n) (g e : ℝ) (h : Ground (L.Q g) e) :
    (n:ℝ)*g^4 / (10*(|g|+4)^2) ≤ e ∧ e ≤ 83000000 * n * g^4 := by
  obtain ⟨w,hw,he⟩ := h.1
  obtain ⟨v,hv,hv'⟩ := L.upper hn g
  exact ⟨(L.lower g _ hw).trans_eq he, (h.2 v hv).trans hv'⟩

end Chain

theorem ground_exists [FiniteDimensional ℂ V] [Nontrivial V] (a : Op V) :
    ∃ e, Ground a e := by
  letI : ProperSpace V := FiniteDimensional.proper ℂ V
  have c : Continuous (energy a) :=
    (a.continuous.norm.pow 2).add ((star a).continuous.norm.pow 2)
  obtain ⟨v,hv,h⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) c.continuousOn
  exact ⟨_,⟨v,mem_sphere_zero_iff_norm.mp hv,rfl⟩,fun w hw =>
    h (mem_sphere_zero_iff_norm.mpr hw)⟩

end SmallCoupling
