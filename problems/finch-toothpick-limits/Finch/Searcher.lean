import Finch.SearchGrid

namespace Finch

/-- Executable all-ties minimization. A single-pass minimum can also be
used, but the simpler quadratic scan of the short list suffices here. -/
def gridSearch (c r : ℕ) : List ℕ :=
  let f := fun n => 4*(sample (r+2) n).1 - c
  (candidates r).filter (fun n =>
    (candidates r).all (fun m => decide (f n*m^2 ≤ f m*n^2)))

theorem gridSearch_spec {c r n : ℕ} (hc : c ≤ 1) :
    n ∈ gridSearch c r ↔ Winner c (r+1) n := by
  rw [winner_iff hc]
  simp only [gridSearch,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  have hh : ∀ i ∈ candidates r, 4*(sample (r+2) i).1 - c = cost c i := by
    intro i hi
    have hu := (cell_bounds.mp (candidates_cell hi)).2
    rw [sample_eq hu]
    rfl
  refine and_congr_right (fun hn => ?_)
  refine forall_congr' (fun m => forall_congr' (fun hm => ?_))
  rw [hh n hn,hh m hm]
  rfl

theorem gridSearch_nonempty {c r : ℕ} (hc : c ≤ 1) :
    ∃ n, n ∈ gridSearch c r := by
  obtain ⟨n,hn⟩ := winner_exists c (r+1)
  exact ⟨n,(gridSearch_spec hc).mpr hn⟩

theorem gridSearch_U {r n : ℕ} : n ∈ gridSearch 1 r ↔
    Cell (r+1) 1 n ∧ ∀ m : ℕ, Cell (r+1) 1 m → U n*m^2 ≤ U m*n^2 := by
  rw [gridSearch_spec (by decide : 1 ≤ 1)]
  unfold Winner Wins
  refine and_congr_right (fun hn => ?_)
  refine forall_congr' (fun m => forall_congr' (fun hm => ?_))
  rw [cost_U hn.pos,cost_U hm.pos,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left_iff (by decide)

end Finch
