import MaximizerStructure.Bounds
import Mathlib.Tactic.Linarith

/-!
For four rows write m(i,j) for the terminal rank of j with i
absent. The two-holder layer is half the inner product of this
array with its transpose. Diagonal entries are zero.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market

def tri (i : Agent 4) : Finset (Agent 4) := univ.erase i

@[simp] theorem mem_tri {i p : Agent 4} : p ∈ tri i ↔ p ≠ i := by simp [tri]
@[simp] theorem card_tri (i : Agent 4) : (tri i).card = 3 := by simp [tri]

variable (I : Market 4)

def cell (i p : Agent 4) := I.trials (tri i) p

@[simp] theorem cell_diag (i : Agent 4) : I.cell i i = 0 :=
  Nat.eq_zero_of_le_zero ((I.run_stopped (tri i)).bound i (by simp))

theorem cell_max (i p : Agent 4) : I.cell i p ≤ 3 := by
  simpa [cell] using I.trials_le (tri i) p

theorem cell_unique {i p q : Agent 4} (hp : I.cell i p = 3) (hq : I.cell i q = 3) :
    p = q := I.trials_unique (S := tri i) (by simp)
      (by rw [card_tri]; exact hp) (by rw [card_tri]; exact hq)

set_option maxHeartbeats 1000000 in
theorem board :
    2 * (I.occupancy 2).card = ∑ i, ∑ j, I.cell i j * I.cell j i := by
  have he : powersetCard 2 (univ : Finset (Agent 4)) =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  have c01 : (univ : Finset (Agent 4)) \ {0,1} = {2,3} := by decide
  have d01 : insert (2 : Agent 4) ({0,1} : Finset (Agent 4)) = tri 3 := by decide
  have e01 : insert (3 : Agent 4) ({0,1} : Finset (Agent 4)) = tri 2 := by decide
  have c02 : (univ : Finset (Agent 4)) \ {0,2} = {1,3} := by decide
  have d02 : insert (1 : Agent 4) ({0,2} : Finset (Agent 4)) = tri 3 := by decide
  have e02 : insert (3 : Agent 4) ({0,2} : Finset (Agent 4)) = tri 1 := by decide
  have c03 : (univ : Finset (Agent 4)) \ {0,3} = {1,2} := by decide
  have d03 : insert (1 : Agent 4) ({0,3} : Finset (Agent 4)) = tri 2 := by decide
  have e03 : insert (2 : Agent 4) ({0,3} : Finset (Agent 4)) = tri 1 := by decide
  have c12 : (univ : Finset (Agent 4)) \ {1,2} = {0,3} := by decide
  have d12 : insert (0 : Agent 4) ({1,2} : Finset (Agent 4)) = tri 3 := by decide
  have e12 : insert (3 : Agent 4) ({1,2} : Finset (Agent 4)) = tri 0 := by decide
  have c13 : (univ : Finset (Agent 4)) \ {1,3} = {0,2} := by decide
  have d13 : insert (0 : Agent 4) ({1,3} : Finset (Agent 4)) = tri 2 := by decide
  have e13 : insert (2 : Agent 4) ({1,3} : Finset (Agent 4)) = tri 0 := by decide
  have c23 : (univ : Finset (Agent 4)) \ {2,3} = {0,1} := by decide
  have d23 : insert (0 : Agent 4) ({2,3} : Finset (Agent 4)) = tri 1 := by decide
  have e23 : insert (1 : Agent 4) ({2,3} : Finset (Agent 4)) = tri 0 := by decide
  rw [I.occupancy_formula,he]
  simp only [sum_insert (by decide : ({0,1} : Finset (Agent 4)) ∉ ({{0,2},{0,3},{1,2},{1,3},{2,3}} : Finset (Finset (Agent 4)))),
    sum_insert (by decide : ({0,2} : Finset (Agent 4)) ∉ ({{0,3},{1,2},{1,3},{2,3}} : Finset (Finset (Agent 4)))),
    sum_insert (by decide : ({0,3} : Finset (Agent 4)) ∉ ({{1,2},{1,3},{2,3}} : Finset (Finset (Agent 4)))),
    sum_insert (by decide : ({1,2} : Finset (Agent 4)) ∉ ({{1,3},{2,3}} : Finset (Finset (Agent 4)))),
    sum_insert (by decide : ({1,3} : Finset (Agent 4)) ∉ ({{2,3}} : Finset (Finset (Agent 4)))),
    sum_singleton,c01,d01,e01,c02,d02,e02,c03,d03,e03,c12,d12,e12,c13,d13,e13,c23,d23,e23,
    prod_insert (by decide : (0 : Agent 4) ∉ ({1} : Finset (Agent 4))),
    prod_insert (by decide : (0 : Agent 4) ∉ ({2} : Finset (Agent 4))),
    prod_insert (by decide : (0 : Agent 4) ∉ ({3} : Finset (Agent 4))),
    prod_insert (by decide : (1 : Agent 4) ∉ ({2} : Finset (Agent 4))),
    prod_insert (by decide : (1 : Agent 4) ∉ ({3} : Finset (Agent 4))),
    prod_insert (by decide : (2 : Agent 4) ∉ ({3} : Finset (Agent 4))),
    prod_singleton]
  have hu : (univ : Finset (Agent 4)) = {0,1,2,3} := by decide
  rw [hu]
  simp only [sum_insert (by decide : (0 : Agent 4) ∉ ({1,2,3} : Finset (Agent 4))),
    sum_insert (by decide : (1 : Agent 4) ∉ ({2,3} : Finset (Agent 4))),
    sum_insert (by decide : (2 : Agent 4) ∉ ({3} : Finset (Agent 4))),
    sum_singleton,I.cell_diag]
  unfold cell
  ring

theorem price (F : Agent 4 → Agent 4 → ℕ)
    (h : ∀ i j, 2 * (I.cell i j * I.cell j i) ≤ F i j + F j i) :
    2 * (I.occupancy 2).card ≤ ∑ i, ∑ j, F i j := by
  have hh : 2 * (∑ i, ∑ j, I.cell i j * I.cell j i) ≤
      ∑ i, ∑ j, (F i j + F j i) := by
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => F j i),← I.board] at hh
  omega

end StableMatching.Market
