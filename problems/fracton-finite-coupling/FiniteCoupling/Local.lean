import FiniteCoupling.Algebra
import FiniteCoupling.Weights

/-! A local anticommutator estimate passes to an extensive global norm
bound. Row estimates retain the multiplicity of directed neighbours. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

abbrev Site (n m : ℕ) := Fin (n+1) × Fin (m+1)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {n m : ℕ}

structure Local (n m : ℕ) (q : Op V) where
  term : Site n m → Op V
  sum : q = ∑ i, term i
  row : ∀ i x, ∑ j, ‖ac (term i) (star (term j)) x‖ ≤ 8*‖x‖

namespace Local
variable {q : Op V} (u : Local n m q)
include u

theorem hamiltonian :
    ham q = ∑ i, ∑ j, ac (u.term i) (star (u.term j)) := by
  have h (i : Site n m) :
      ∑ j, ac (u.term i) (star (u.term j)) = u.term i * star q + star q * u.term i := by
    have e : star q = ∑ j, star (u.term j) := by rw [← star_sum,← u.sum]
    rw [e,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    rfl
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← u.sum]
  exact add_comm _ _

theorem norm (x : V) : ‖ham q x‖ ≤ 8*volume n m*‖x‖ := by
  rw [u.hamiltonian,LinearMap.sum_apply]
  calc
    _ ≤ ∑ i, ‖(∑ j, ac (u.term i) (star (u.term j))) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Site n m, 8*‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [LinearMap.sum_apply]
      exact (norm_sum_le _ _).trans (u.row i x)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Site,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,volume,side]
      ring

end Local
end FiniteCoupling
