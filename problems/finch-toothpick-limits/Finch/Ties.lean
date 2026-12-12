import Finch.Searcher
import Mathlib.Tactic.Tauto

namespace Finch

theorem ties₄ (n : ℕ) : Winner 1 2 n ↔ n = 5 ∨ n = 7 := by
  have hh : gridSearch 1 1 = [5,5,5,5,5,5,7,7,7,7] := by decide +kernel
  rw [←gridSearch_spec (by decide : 1 ≤ 1) (r := 1),hh]
  simp only [List.mem_cons,List.not_mem_nil]
  tauto

theorem ties₈ (n : ℕ) : Winner 1 3 n ↔ n = 11 := by
  have hh : gridSearch 1 2 = [11,11] := by decide +kernel
  rw [←gridSearch_spec (by decide : 1 ≤ 1) (r := 2),hh]
  simp

end Finch
