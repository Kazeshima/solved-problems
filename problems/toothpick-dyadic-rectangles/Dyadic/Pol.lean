import Dyadic.Crosses

namespace Sieve

/-- At stage 2^K group the clusters by their number of rectangles. -/
def ofSize (K s : ℕ) := {z ∈ clusters (K-1) | z.ncard = 4*s}

theorem size_class {K m : ℕ} (hm : 1 ≤ m) (hk : m < K) :
    ofSize K (K-m) = level (K-1) (m-1) := by
  ext z
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,h⟩
    rw [(cross_size _ _).2] at h
    change u.length < K-1 at hu
    exact ⟨u,show u.length = m-1 by omega,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    change u.length = m-1 at hu
    refine ⟨⟨u,show u.length < K-1 by omega,rfl⟩, ?_⟩
    rw [(cross_size _ _).2]
    omega

/-- A139250, O. E. Pol, May 20, 2010. -/
theorem pol {K : ℕ} (hk : 2 ≤ K) :
    (∀ a, Face (2^K) a ↔ ∃ z ∈ clusters (K-1), a ∈ z) ∧
    (clusters (K-1)).PairwiseDisjoint id ∧
    (∀ m : ℕ, 1 ≤ m → m < K → (ofSize K (K-m)).ncard = 4^(m-1)) ∧
    (clusters (K-1)).ncard = (4^(K-1)-1)/3 := by
  have hc := (cluster_count (K-1)).2
  refine ⟨?_,cross_disjoint _,?_,by omega⟩
  · intro a
    have he := rank_step (K-1)
    rw [show K-1+1 = K by omega] at he
    rw [he, cross_partition]
  · intro m hm ht
    rw [size_class hm ht]
    exact (level_count (by omega)).1

end Sieve
