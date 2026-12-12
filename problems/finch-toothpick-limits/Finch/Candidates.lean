import Finch.Witness

namespace Finch

def thresholds (r : ℕ) : List ℕ :=
  0 :: (List.range (r+1)).flatMap (fun i =>
    (List.range (r+1)).map fun j => 3^i*2^j)

def candidates (r : ℕ) : List ℕ :=
  (thresholds (r+1)).map (fun t => greedy t 1 r 1 3)

theorem candidates_length (r : ℕ) : (candidates r).length = (r+2)^2+1 := by
  have hh (xs : List ℕ) : (xs.flatMap (fun i =>
      (List.range (r+2)).map fun j => 3^i*2^j)).length = xs.length*(r+2) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold candidates thresholds
  rw [List.length_map,List.length_cons,hh,List.length_range,sq]

theorem candidates_cell {r n : ℕ} (h : n ∈ candidates r) : Cell (r+1) 1 n := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact greedy_cell _ _ _ _ _

theorem Winner.candidate {c r n : ℕ} (hc : c ≤ 1) (h : Winner c (r+1) n) :
    n ∈ candidates r := by
  obtain ⟨t,ht,hl,he⟩ := round_down (cost c n) (2*n) r 1 1
  have hh := he t le_rfl hl
  have hg := greedy_eq h.1 (h.support hc) (h.odd hc)
  rw [weight_one] at hg
  refine List.mem_map.mpr ⟨t,?_,hh.trans hg⟩
  unfold thresholds
  rcases ht with rfl | ⟨i,j,hij,rfl⟩
  · simp
  · exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩))

end Finch
