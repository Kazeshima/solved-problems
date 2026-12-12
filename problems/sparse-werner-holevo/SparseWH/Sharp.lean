import SparseWH.NoFive
import SparseWH.Twelve
import SparseWH.Three
import SparseWH.Weights
import SparseWH.Two
import SparseWH.Six
import SparseWH.FourAll

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {n d : ℕ}

theorem sharp_one : RestrictedRank 1 d ↔ 1 ≤ d := by
  rw [unrestricted_iff (by decide)]
  exact ⟨positive (by decide),one.mono⟩

theorem sharp_even (hn : 0 < n) (he : n%2=0) : RestrictedRank n d ↔ 1 ≤ d := by
  rw [unrestricted_iff hn]
  exact ⟨positive hn,(even hn he).mono⟩

theorem sharp_three : RestrictedRank 3 d ↔ 2 ≤ d := by
  rw [unrestricted_iff (by decide)]
  exact ⟨odd_lower (by decide) (by decide),Qutrit.two.mono⟩

theorem sharp_five : RestrictedRank 5 d ↔ 3 ≤ d := by
  rw [unrestricted_iff (by decide)]
  constructor
  · intro h
    by_contra hd
    exact Five.no_two (h.mono (by omega))
  exact (three_mod_one (by decide) (by decide)).mono

theorem sharp_eight (hn : 17 ≤ n) (hm : n%8=1) : RestrictedRank n d ↔ 2 ≤ d := by
  rw [unrestricted_iff (by omega)]
  exact sharp_square_orders hn hm

theorem sharp_twelve (hm : n%12=3) : RestrictedRank n d ↔ 2 ≤ d := by
  rw [unrestricted_iff (by omega)]
  exact ⟨odd_lower (by omega) (by omega),(Triad.all_orders hm).mono⟩

theorem at_most_three (hn : 0 < n)
    (h7 : n≠7) (h9 : n≠9) (h11 : n≠11) (h19 : n≠19) :
    RestrictedRank n 3 := by
  rw [unrestricted_iff hn]
  by_cases he : n%2=0
  · exact (even hn he).mono (by decide)
  by_cases hm : n%4=1
  · exact three_mod_one hm h9
  by_cases h : n%12=3
  · exact (Triad.all_orders h).mono (by decide)
  exact three_large (by omega)

end SparseWH
