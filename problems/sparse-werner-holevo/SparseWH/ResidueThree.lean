import SparseWH.Last
import SparseWH.Combine

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Zig

variable {r : ℕ} [NeZero (2*r)]

theorem cardV (r : ℕ) [NeZero (2*r)] : Fintype.card (V r) = 4*r+3 := by
  simp [V,Sites,Z,ZMod.card]
  omega

theorem solution (hr : 5 ≤ r) : Witness (V r) 3 := by
  choose P hP using fun i => tracks (full hr i) (ready hr i)
  obtain ⟨L,hL⟩ := final_round hr
  let Q : Option (Fin r) → Packet (V r) := fun j => j.elim L P
  have hn : Fintype.card (V r) ≠ 0 := by rw [cardV]; omega
  apply combine (R := fun _ => Bool × Fin (Fintype.card (V r))) (fun j => (Q j).table hn)
  · rintro (_|i)
    · exact hL.thin.entry hn
    exact (hP i).thin.entry hn
  · rintro (_|⟨(_|x),u⟩) (_|⟨(_|y),v⟩)
    · exact ⟨none,hL.pole none none⟩
    · exact ⟨none,hL.pole none (some v)⟩
    · obtain ⟨i,b,rfl⟩ := cover y
      exact ⟨some i,(hP i).tip b v⟩
    · exact ⟨none,hL.pole (some u) none⟩
    · exact ⟨none,hL.pole (some u) (some v)⟩
    · obtain ⟨i,hi⟩ := pole (by omega) y
      exact ⟨some i,(hP i).along _ _ (Or.inl hi) u v⟩
    · obtain ⟨i,b,rfl⟩ := cover x
      exact ⟨some i,Packet.covers_symm ((hP i).tip b u)⟩
    · obtain ⟨i,hi⟩ := pole (by omega) x
      exact ⟨some i,(hP i).along _ _ (Or.inl hi.symm) u v⟩
    by_cases h : x=y
    · subst y
      obtain ⟨i,b,rfl⟩ := cover x
      exact ⟨some i,(hP i).pair b u v⟩
    rcases links (by omega) x y h with rfl|rfl|⟨i,hi⟩
    · exact ⟨none,hL.along x u v⟩
    · exact ⟨none,Packet.covers_symm (hL.along y v u)⟩
    exact ⟨some i,(hP i).along _ _ (Or.inl hi) u v⟩
  simp [cardV]
  ring

end Zig

theorem three_mod_three {r : ℕ} (hr : 5 ≤ r) : Achieves (4*r+3) 3 := by
  letI : NeZero (2*r) := ⟨by omega⟩
  apply Witness.achieves (by omega)
  apply (Zig.solution hr).congr
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin,Zig.cardV])

end SparseWH
