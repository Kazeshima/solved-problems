import ConvexPatterns.TripleCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The exact number of forbidden patterns at the shortest possible length. -/
namespace ConvexPatterns
open List
open scoped Classical
noncomputable section

variable {m k : ℕ}

theorem count_via_pairs (hk : 2*m+1 ≤ k) (s : Finset (ℕ × ℕ))
    (hs : ∀ x y, (x,y) ∈ s ↔ extremes m k x y) :
    (forbidden k (m+3)).card = s.card * (m+1).factorial := by
  let f := fun t : ℕ × ℕ => prescribed (m+3) t.1 t.2
  have he : forbidden k (m+3) = s.biUnion f := by
    ext p
    rw [mem_forbidden,Finset.mem_biUnion]
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨x,y,hxy,ht⟩ := (shortest_iff hp hk).mp hq
      exact ⟨(x,y),(hs x y).mpr hxy,mem_prescribed.mpr ⟨hp,ht⟩⟩
    · rintro ⟨⟨x,y⟩,hp,hq⟩
      obtain ⟨hu,hv⟩ := mem_prescribed.mp hq
      exact ⟨hu,(shortest_iff hu hk).mpr ⟨x,y,(hs _ _).mp hp,hv⟩⟩
  have hd : (↑s : Set (ℕ × ℕ)).PairwiseDisjoint f := by
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    exact prescribed_distinct h
  rw [he,Finset.card_biUnion hd]
  have hc : ∀ z ∈ s, (f z).card = (m+1).factorial := by
    rintro ⟨x,y⟩ hz
    exact prescribed_count ((hs x y).mp hz)
  rw [Finset.sum_congr rfl hc,Finset.sum_const]
  rfl

theorem shortest_two (hk : k = 2*m+2 ∨ (k = 1 ∧ m=0)) :
    (forbidden k (m+3)).card = 2 * (m+1).factorial := by
  let s : Finset (ℕ × ℕ) := {(m+2,m+1),(m+1,m+2)}
  have hs : ∀ x y, (x,y) ∈ s ↔ extremes m k x y := by
    intro x y
    simp only [s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,extremes]
    omega
  rw [count_via_pairs (by omega) s hs]
  simp [s]

theorem shortest_four (hm : 1 ≤ m) :
    (forbidden (2*m+1) (m+3)).card = 4 * (m+1).factorial := by
  let s : Finset (ℕ × ℕ) := {(m+2,m+1),(m+1,m+2),(m+2,m),(m,m+2)}
  have hs : ∀ x y, (x,y) ∈ s ↔ extremes m (2*m+1) x y := by
    intro x y
    simp only [s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,extremes]
    omega
  rw [count_via_pairs (le_refl _) s hs]
  simp [s]

theorem shortest_card (hk : 1 ≤ k) :
    (forbidden k ((k+1)/2+2)).card =
      (if k%2 = 1 ∧ k ≥ 3 then 4 else 2) * ((k+1)/2).factorial := by
  obtain ⟨m,hm⟩ : ∃ m, (k+1)/2 = m+1 := ⟨(k+1)/2-1,by omega⟩
  rw [hm,show m+1+2=m+3 by omega]
  split
  · rw [show k=2*m+1 by omega]
    exact shortest_four (by omega)
  · exact shortest_two (by omega)

theorem shortest_length (hk : 1 ≤ k) :
    (∀ n < (k+1)/2+2, forbidden k n = ∅) ∧ (forbidden k ((k+1)/2+2)).Nonempty := by
  constructor
  · intro n hn
    exact shorter_empty (m:=(k+1)/2-1) (by omega) (by omega)
  · rw [← Finset.card_pos,shortest_card hk]
    exact Nat.mul_pos (by split <;> decide) (Nat.factorial_pos _)

end
end ConvexPatterns
