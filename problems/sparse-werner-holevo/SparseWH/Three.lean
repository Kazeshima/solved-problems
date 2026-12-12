import SparseWH.ResidueOne
import SparseWH.ResidueThree
import SparseWH.Even

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

open Rounds

theorem three_mod_one {n : ℕ} (hm : n%4=1) (he : n ≠ 9) : Achieves n 3 := by
  by_cases h : n=1
  · subst n
    exact one.mono (by decide)
  apply Witness.achieves (by omega)
  by_cases h' : n=5
  · apply Quad.small.congr
    exact Fintype.equivOfCardEq (by simp [Quad.V,Sites,Points,h'])
  let t := (n-13)/8
  by_cases ht : n=8*t+13
  · apply (Quad.schedule (odd_schedule t) odd_ready).congr
    exact Fintype.equivOfCardEq (by simp [Quad.V,Sites,Points,cardZ,ht]; omega)
  have he' : n=8*t+17 := by omega
  apply (Quad.schedule (even_schedule (t := t) (fun _ => none)) even_ready).congr
  exact Fintype.equivOfCardEq (by simp [Quad.V,Sites,Points,Color,cardZ,he']; omega)

/-- There is a three-sparse minimizing family in every order from 20 on. -/
theorem three_large {n : ℕ} (hn : 20 ≤ n) : Achieves n 3 := by
  by_cases h : n%2=0
  · exact (even (by omega) h).mono (by decide)
  by_cases hm : n%4=1
  · exact three_mod_one hm (by omega)
  convert three_mod_three (r := n/4) (by omega) using 1
  omega

end SparseWH
