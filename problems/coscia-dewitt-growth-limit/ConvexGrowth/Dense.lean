import ConvexGrowth.Markers
import ConvexGrowth.Charge
import ConvexGrowth.Excursions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A concrete bound for the sum of deleted excursion lengths,
using the adjusted cut witnesses and the original marker lists. -/
namespace ConvexGrowth
open List

/-- All eligible excursions omit the one protected by the top edge.
The adjusted cut is t and u is its unadjusted position. -/
def Dense (M h u S d : ℕ) :=
  ∃ (t : ℕ) (E : List (List ℕ)), h < t ∧ t ≤ u+S ∧ M^4 < 2*(E.length+1) ∧
    excursionWidth t E ≤ 22*M ∧ E.flatten.Nodup ∧ (∀ x ∈ E.flatten, h ≤ x) ∧
    ∀ p ∈ E, d ≤ p.length

variable {M h u S d N : ℕ} {H T : Finset ℕ} {tag side stop loss : ℕ → ℕ}

theorem dense_cost (hM : 100 ≤ M) (he : Dense M h u S d) :
    M^4*d ≤ 3*(u+S-h) := by
  obtain ⟨t,E,ht,hu,h₁,h₂,h₃,h₄,h₅⟩ := he
  have hn := near_count (by omega : 0 < t) E
  have ha : 100^3*M ≤ M^4 := by
    rw [pow_succ M 3]
    exact Nat.mul_le_mul_right M (Nat.pow_le_pow_left hM _)
  have hc : M^4 ≤ 3 * (E.filter (below t)).length := by omega
  apply le_trans (Nat.mul_le_mul_right d hc)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 3 ((short_near h₅ h₃ h₄ t).trans (by omega))

theorem dense_losses (hM : 100 ≤ M) (ht : 0 ∈ T)
    (hm : Marked H T tag (21*M+10)) (hs : Separated H tag side S 4)
    (hf : FirstMarker H T S stop) (hN : ∀ h ∈ H, stop h + S ≤ N)
    (hd : ∀ h ∈ H, Dense M h (stop h) S (loss h)) :
    M^3 * (∑ h ∈ H, loss h) ≤ 360*N := by
  have ha := total_loss ht (marked_windows ht hm hs) (marked_gaps hm 4) hf hN
    (fun h hh => dense_cost hM (hd h hh))
  apply le_of_mul_le_mul_left _ (show 0 < M by omega)
  rw [← Nat.mul_assoc,← pow_succ']
  apply ha.trans
  have h₀ : 21*M+10+4 ≤ 40*M := by omega
  nlinarith [Nat.mul_le_mul_left N h₀]

end ConvexGrowth
