import MirrorSchur.RealSquares
import Mathlib.Topology.Instances.Matrix

/-! Entrywise real rounding and integral Gram matrices. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def integral (M : Mat (Fin n)) : Prop := ∀ i j, ∃ z : ℤ, M i j = z

def grid (M : Mat (Fin n)) (k : ℕ) : Mat (Fin n) :=
  Matrix.of fun i j => (⌊(M i j).re * k⌋ : ℤ)

def gramGrid (M : Mat (Fin n)) (k : ℕ) := (grid M k)ᴴ * grid M k

def lattice (B D : Mat (Fin n)) (k : ℕ) := 1 + (gramGrid B k + gramGrid D k)

theorem lattice_pd (B D : Mat (Fin n)) (k : ℕ) : (lattice B D k).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_conjTranspose_mul_self _).add
    (posSemidef_conjTranspose_mul_self _))

theorem grid_integer (M : Mat (Fin n)) (k : ℕ) : integral (gramGrid M k) := by
  intro i j
  refine ⟨∑ a, ⌊(M a i).re*k⌋ * ⌊(M a j).re*k⌋, ?_⟩
  simp [gramGrid, grid, mul_apply]

theorem lattice_integer (B D : Mat (Fin n)) (k : ℕ) : integral (lattice B D k) := by
  intro i j
  obtain ⟨x,hx⟩ := grid_integer B k i j
  obtain ⟨y,hy⟩ := grid_integer D k i j
  refine ⟨(if i = j then 1 else 0) + (x+y), ?_⟩
  simp [lattice, one_apply, hx, hy]

theorem round_limit (x : ℝ) :
    Tendsto (fun k : ℕ => (⌊x * k⌋:ℝ) / k) atTop (𝓝 x) := by
  have h : Tendsto (fun k : ℕ => x - 1/(k:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h' : (0:ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ h', sub_mul, div_mul_cancel₀ _ h'.ne']
    linarith [Int.lt_floor_add_one (x*k)]
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)).mpr (Int.floor_le _)

end
end MirrorSchur
