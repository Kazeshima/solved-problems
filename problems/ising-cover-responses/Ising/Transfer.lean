import Ising.Normalized

/-!
The power-series part of the one-edge transfer argument. The matrix
factorization which supplies the parameters is proved in the paper.
-/
noncomputable section
namespace Ising
open PowerSeries

theorem Good.geometric {f : S} {k : ℕ} (h : Good k f) (h0 : ct f = 0) :
    Good k (1-f)⁻¹ := by
  have hn : constantCoeff ℝ (1-f) ≠ 0 := by
    change ct (1-f) ≠ 0
    rw [map_sub,map_one,h0,sub_zero]
    exact one_ne_zero
  have he : (1-f)⁻¹ = 1 + f * (1-f)⁻¹ := by
    have hu := PowerSeries.mul_inv_cancel (1-f) hn
    rw [sub_mul,one_mul] at hu
    exact sub_eq_iff_eq_add.mp hu
  intro n hn'
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [he,map_add]
    refine add_nonneg (Good.one n hn') ?_
    rw [atN,coeff_mul]
    refine Finset.sum_nonneg fun ab hab => ?_
    have eq := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 = 0
    · simp [h1,show constantCoeff ℝ f = 0 from h0,coeff_zero_eq_constantCoeff_apply]
    exact mul_nonneg (h _ (by omega)) (ih ab.2 (by omega) (by omega))

namespace Data
variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Data V A) (t : A → Bool) (F : Finset A) (x : V) (i : Bool)

/-- Each spectral factor in the cyclic transfer calculation is good
separately. Here a is half the Chebyshev factor and b includes the
positive scalar normalizing the fibre size. -/
theorem transfer_term (h : G.Intersecting t F) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    Good k (c b * (G.relative t F *
      ((G.lift t).g (both F) (x,i) - G.g F x)) * (1 - c a * (1 - G.relative t F))⁻¹) := by
  apply ((Good.const hb).mul (G.scaled_response t F x i h k)).mul
  apply ((Good.const ha).mul (G.loss_good t F h k)).geometric
  simp [relative]

end Data
end Ising
