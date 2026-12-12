import SmallCoupling.Link

/-! Identification of the algebraic periodic row and its signed homology character. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Fracton Graded

namespace Chain
variable {n : ℕ} (L : Chain (n+1) V)

theorem links_sum :
    row (fun i => (L.nodes i).c) (fun i => (L.links i).c) = L.Q₀.toLinearMap := by
  let f := fun i : Fin (n+1) => (L.links i).c * (L.nodes (i+1)).c * (L.nodes i).c
  have t : (∑ i, f i) = L.Q₀.toLinearMap := by
    apply LinearMap.ext
    intro x
    change _ = (∑ i, L.q i) x
    rw [LinearMap.sum_apply,ContinuousLinearMap.sum_apply]
    apply Fintype.sum_equiv (ZMod.finEquiv _).toEquiv
    intro i
    exact DFunLike.congr_fun (L.links_step i) x
  rw [← t,Fin.sum_univ_castSucc]
  simp only [f,Fin.last_add_one,Fin.coeSucc_eq_succ]
  rfl

theorem character [FiniteDimensional ℂ V] [Nontrivial V] {z : ℂ} (hz : ‖z‖ = 1) :
    Witness L.Q₀.toLinearMap L.U.toLinearMap z n := by
  rw [← L.links_sum,← L.nodes_sum]
  exact weighted_row L.nodes L.links L.nodes_apart L.links_apart L.node_link hz

end Chain
end SmallCoupling
