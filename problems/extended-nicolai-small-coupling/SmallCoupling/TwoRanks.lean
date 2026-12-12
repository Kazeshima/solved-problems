import SmallCoupling.Lift
import SmallCoupling.Exponential

/-! The number of quartic branches from two integer ranks in a Fock basis. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Fracton Graded LinearMap

private theorem two_ranks {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {q u : End ℂ W}
    (anti : ∀ x, u (q x) = -q (u x))
    (acyclic : LinearMap.ker u = LinearMap.range u)
    (lift : (LinearMap.ker q).map u ⊓ LinearMap.range q =
      LinearMap.range q ⊓ LinearMap.ker u) :
    count q - 2*onCycles q u = 2*rk q - 4*rk (u.comp q) := by
  have t := dim_sum ((LinearMap.ker q).map u) (LinearMap.range q)
  have a := rank_null q
  have b := rank_null u
  have c := dim_map (LinearMap.ker q) u
  have d := dim_map (LinearMap.range q) u
  have f := dim_map (LinearMap.ker u) q
  have e : (LinearMap.ker u).map q = (LinearMap.range q).map u := by
    have hu : u.comp q = -(q.comp u) := LinearMap.ext anti
    rw [acyclic,← range_comp,← range_comp,hu,range_neg]
  rw [e,inf_comm] at f
  rw [lift] at t
  unfold rk at a b
  rw [← acyclic] at b
  unfold count onCycles rk
  rw [range_comp]
  omega

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

omit [Nontrivial V] in
theorem cubic_count :
    (finrank ℂ L.K₀ : ℤ) = count L.Q₀.toLinearMap :=
  (harmonic_model (q := L.Q₀.toLinearMap) L.cubic_nil).dimension

theorem quartic_count :
    (finrank ℂ (LinearMap.range L.A.toLinearMap) : ℤ) =
      2 * rk L.Q₀.toLinearMap - 4 * rk (L.U.toLinearMap.comp L.Q₀.toLinearMap) := by
  have m := harmonic_model (q := L.Q₀.toLinearMap) L.cubic_nil
  have cyc : ∀ x, L.Q₀ x = 0 → L.Q₀ (L.U x) = 0 := by
    intro x hx
    simpa [hx] using (L.cubic_anti x).symm
  have a : onCycles L.Q₀.toLinearMap L.U.toLinearMap = rk L.δ :=
    m.on_cycles (compressed_induced L.cubic_nil L.cubic_anti) cyc
  rw [L.residue_count, count, m.dimension, ← a]
  exact two_ranks L.cubic_anti L.acyclic_U L.lift_inter

end Chain
end SmallCoupling
