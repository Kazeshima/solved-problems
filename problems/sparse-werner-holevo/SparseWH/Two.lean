import SparseWH.Seeds
import SparseWH.Finite
import SparseWH.NoMono

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

open Plan

theorem order73 : Kit 18 := by
  simpa using assemble (unpack table3 check3) order17 (by simpa using order25)

theorem order89 : Kit 22 := by
  simpa using assemble (unpack table4 check4) order17 (by simpa using order25)

theorem order121 : Kit 30 := by
  simpa using assemble (unpack table5 check5) order17 (by simpa using order41)

theorem small {h : ℕ} (hl : 4 ≤ h) (he : h%2 = 0) (hu : h < 32) : Kit h := by
  have hh : h=4 ∨ h=6 ∨ h=8 ∨ h=10 ∨ h=12 ∨ h=14 ∨ h=16 ∨ h=18 ∨ h=20 ∨
      h=22 ∨ h=24 ∨ h=26 ∨ h=28 ∨ h=30 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact order17
  · exact order25
  · exact order33
  · exact order41
  · exact family (m := 1) (d := 0) (by decide) order17 kit_zero
  · exact order57
  · exact family (m := 1) (d := 2) (by decide) order17 order17
  · exact order73
  · exact family (m := 2) (d := 0) (by decide) order17 kit_zero
  · exact order89
  · exact family (m := 2) (d := 2) (by decide) order17 order17
  · exact family (m := 2) (d := 3) (by decide) order17 order25
  · exact family (m := 3) (d := 0) (by decide) order17 kit_zero
  exact order121

theorem all_orders {h : ℕ} (hl : 4 ≤ h) (he : h%2=0) : Kit h := by
  by_cases hu : h < 32
  · exact small hl he hu
  by_cases h0 : h%8=0
  · convert family (m := h/8-1) (d := 2) (by omega) order17 order17 using 1
    omega
  by_cases h1 : h%8=2
  · convert family (m := h/8-1) (d := 3) (by omega) order17 order25 using 1
    omega
  by_cases h2 : h%8=4
  · convert family (m := h/8) (d := 0) (by omega) order17 kit_zero using 1
    omega
  convert family (m := h/8-1) (d := 5) (by omega) order17 order41 using 1
  omega

end Houses

/-- No outside design-existence theorem is needed. -/
theorem two_square_orders {n : ℕ} (hn : 17 ≤ n) (hm : n%8=1) : Achieves n 2 := by
  convert (Houses.all_orders (h := n/4) (by omega) (by omega)).achieves using 1
  omega

theorem sharp_square_orders {n d : ℕ} (hn : 17 ≤ n) (hm : n%8=1) :
    Achieves n d ↔ 2 ≤ d := by
  exact ⟨odd_lower (by omega) (by omega),(two_square_orders hn hm).mono⟩

end SparseWH
