import ConvexPatterns.Small
import ConvexPatterns.Large
import ConvexPatterns.Basis
import Mathlib.Data.Set.Finite.Lattice

/-! No finite exact list can describe the consecutive-pattern closure. -/
namespace ConvexPatterns
open LocalConvex List

variable {k : ℕ}

theorem basis_unbounded (hk : k ≥ 1) (m : ℕ) :
    ∃ p ∈ basis k, m < p.length := by
  by_cases hk' : k ≤ 2
  · have hl := (returnLow_perm k m).length_eq
    rw [length_range] at hl
    exact ⟨_,⟨_,returnLow_perm k m,returnLow_minimal hk hk' m⟩,by omega⟩
  · obtain ⟨t,rfl⟩ : ∃ t, k=t+3 := ⟨k-3,by omega⟩
    have hl := (steep_perm (t+1) m).length_eq
    rw [length_range] at hl
    exact ⟨_,⟨_,steep_perm (t+1) m,steep_minimal t m⟩,by omega⟩

theorem basis_infinite (hk : k ≥ 1) : (basis k).Infinite := by
  intro hf
  obtain ⟨m,hm⟩ := (hf.image List.length).bddAbove
  obtain ⟨p,hp,hu⟩ := basis_unbounded hk m
  exact Nat.not_lt_of_ge (hm ⟨p,hp,rfl⟩) hu

theorem exact_infinite (hk : k ≥ 1) {s : Set (List ℕ)}
    (hs : ∀ q ∈ s, ∃ n, q ~ range n)
    (he : ∀ n p, p ~ range n → (Realized k p ↔ avoids s p)) : s.Infinite :=
  (basis_infinite hk).mono (basis_subset hs he)

end ConvexPatterns
