import MaximizerStructure.Four

/-!
The three possible first-choice partitions of four-row maximizers
all occur. Each table gives the protecting holder assignment and
the free counters, packed in base eight in the same format as the
companion finite certificates.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum

private def table22 : Table := fun i =>
  ([(0,0),(0,0),(0,1),(1,576),(64,0),(1,520),(8,514),(10,512),
    (512,64),(1,136),(8,130),(10,128),(512,9),(129,8),(136,3),(139,0)] :
      List (ℕ × ℕ)).getD i (0,0)

private def table31 : Table := fun i =>
  ([(0,0),(0,0),(0,1),(1,512),(0,9),(1,520),(8,514),(10,512),
    (512,0),(1,72),(8,66),(10,64),(64,18),(66,16),(80,3),(83,0)] :
      List (ℕ × ℕ)).getD i (0,0)

theorem initial_size (A : Market 4)
    (indices : ∀ e : Event 4, A.position e = A.ask e + 1) :
    (A.starters 0).card = (univ.filter (fun p => A.ask (p,0) = 0)).card := by
  apply congrArg card
  ext p
  rw [A.mem_starters,mem_filter]
  constructor
  · intro h
    have hh := A.target_position p (by decide : 0 < 4)
    rw [h,indices] at hh
    exact ⟨mem_univ _,by omega⟩
  · intro h
    exact A.target_of_position (e := (p,0)) (r := 0) (by rw [indices,h.2])

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pair22_four :
    (pair 4 2).states.card = maximum 4 ∧ ((pair 4 2).starters 0).card = 2 := by
  have hi : ∀ e : Event 4, (pair 4 2).position e = (pair 4 2).ask e + 1 := by decide +kernel
  refine ⟨le_antisymm (le_maximum _) ?_,?_⟩
  · rw [exact_four]
    apply certificate_bound (pair 4 2) table22 52 hi
    · decide +kernel
    · decide +kernel
  · rw [initial_size _ hi]
    decide +kernel

theorem pair31_four :
    (pair 4 3).states.card = maximum 4 ∧ ((pair 4 3).starters 0).card = 3 := by
  have hi : ∀ e : Event 4, (pair 4 3).position e = (pair 4 3).ask e + 1 := by decide +kernel
  refine ⟨le_antisymm (le_maximum _) ?_,?_⟩
  · rw [exact_four]
    apply certificate_bound (pair 4 3) table31 52 hi
    · decide +kernel
    · decide +kernel
  · rw [initial_size _ hi]
    decide +kernel

theorem common_four :
    (pair 4 4).states.card = maximum 4 ∧ ((pair 4 4).starters 0).card = 4 := by
  have hi : ∀ e : Event 4, (pair 4 4).position e = (pair 4 4).ask e + 1 := by decide +kernel
  refine ⟨le_antisymm (le_maximum _) ?_,?_⟩
  · rw [exact_four]
    exact identical4_lower
  · rw [initial_size _ hi]
    decide +kernel

end StateMaximum
