import UnitalOrders.Tangent
import Mathlib.Analysis.Convex.Birkhoff

/-! # Weighted supporting inequalities after a doubly stochastic change of coordinates -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem elt_permute (σ : Equiv.Perm ι) (f : ι → ℝ) (k : ℕ) :
    elt univ k f = elt univ k (fun i => f (σ i)) := by
  unfold elt
  conv_lhs => rw [← map_univ_of_surjective (f := σ.toEmbedding) σ.surjective,
    powersetCard_map,sum_map]
  exact sum_congr rfl fun s _ => prod_map s σ.toEmbedding f

theorem pick_perm {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (f w : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, (∑ i, f (σ i) * w i) ≤ ∑ i, (∑ j, M i j * f j) * w i := by
  classical
  obtain ⟨p,hp,ht,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hc (i : ι) : (∑ j, M i j * f j) = ∑ σ, p σ * f (σ i) := by
    conv_lhs => rw [← he]
    simp only [Matrix.sum_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp [Matrix.smul_apply,Equiv.toPEquiv_apply]
  obtain ⟨σ,_,hs⟩ := exists_min_image univ (fun σ : Equiv.Perm ι => ∑ i, f (σ i) * w i)
    univ_nonempty
  refine ⟨σ, ?_⟩
  simp only [hc,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  conv_lhs => rw [← one_mul (∑ i, f (σ i) * w i),← ht,sum_mul]
  exact sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hs τ hτ) (hp τ)

theorem compare_elt {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {k : ℕ} (hk : k+1 ≤ univ.card (α := ι))
    (h : (∑ i, (∑ j, M i j * y j) * elt (univ.erase i) k x) ≤
      ∑ i, x i * elt (univ.erase i) k x) :
    elt univ (k+1) y ≤ elt univ (k+1) x := by
  obtain ⟨σ,hs⟩ := pick_perm hM y (fun i => elt (univ.erase i) k x)
  rw [elt_permute σ]
  apply tangent hk hx fun i => hy (σ i)
  simp only [sub_mul,sum_sub_distrib]
  exact sub_nonpos.mpr (hs.trans h)

end
end UnitalOrders
