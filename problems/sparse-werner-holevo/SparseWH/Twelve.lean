import SparseWH.Fabric
import SparseWH.Six

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

open Rounds

theorem from_factor {I : Type} [Fintype I] (P : Factor I) {m : ℕ}
    (h : Fintype.card I = m) : Achieves (12*m+3) 2 := by
  apply (Fabric.loom (expand P)).solve
  · simp [Here,Patch,Six,X,h]
    omega
  simp [h]
  omega

theorem all_orders {n : ℕ} (hm : n%12=3) : Achieves n 2 := by
  let m := n / 12
  by_cases h : m=0
  · rw [show n=3 by omega]
    exact Qutrit.two
  by_cases h1 : m=1
  · rw [show n=15 by omega]
    exact Certificate.order15
  by_cases h2 : m=2
  · rw [show n=27 by omega]
    exact Certificate.order27
  let t := (m-3)/2
  rw [show n=12*m+3 by omega]
  by_cases ho : m%2=1
  · exact from_factor (odd t) (by rw [cardZ];omega)
  exact from_factor (evenColor t) (by simp [Rounds.Color,cardZ];omega)

end Triad

end SparseWH
