import SparseWH.Partners

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable (D : Family) {a b c d e : V} {i j : Idx}

theorem another {x : Edge} (h : i ∈ D.T x) : ∃ y, y≠x ∧ i ∈ D.T y := by
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp (D.counts.2 i)
  have he' (u : Edge) : i ∈ D.T u ↔ u=y ∨ u=z := by
    rw [← D.used_iff,he]
    simp
  rcases (he' x).mp h with rfl|rfl
  · exact ⟨z,hyz.symm,(he' z).mpr (Or.inr rfl)⟩
  exact ⟨y,hyz,(he' y).mpr (Or.inl rfl)⟩

theorem overlap_count {x y : Edge} (h : x ≠ y) (hx : i ∈ D.T x) (hy : i ∈ D.T y) :
    2 ≤ (D.T x ∩ D.T y).card := by
  obtain ⟨h1,h2,_,_⟩ := D.apart h hx hy
  exact overlap (by simp [Same,h1,h2]) hx hy

theorem unique_partner {x y z : Edge} (hy : y ≠ x) (hz : z ≠ x)
    (hx : i ∈ D.T x) (hi : i ∈ D.T y) (hx' : j ∈ D.T x) (hj : j ∈ D.T z) : y=z := by
  by_contra he
  have hd : Disjoint (D.T x ∩ D.T y) (D.T x ∩ D.T z) := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨h1,h2⟩ := mem_inter.mp hk
    have h3 := (mem_inter.mp hk').2
    have ht : ({y,z,x} : Finset Edge) ⊆ D.used k :=
      insert_subset ((D.used_iff k y).mpr h2)
        (insert_subset ((D.used_iff k z).mpr h3) (singleton_subset_iff.mpr ((D.used_iff k x).mpr h1)))
    have hh := card_le_card ht
    simp [hy,hz,he,D.counts.2 k] at hh
  have ht : D.T x ∩ D.T y ∪ D.T x ∩ D.T z ⊆ D.T x :=
    union_subset inter_subset_left inter_subset_left
  have hh := card_le_card ht
  rw [card_union_of_disjoint hd,D.counts.1 x] at hh
  have := D.overlap_count hy.symm hx hi
  have := D.overlap_count hz.symm hx' hj
  omega

theorem pair (x : Edge) : ∃ y, y ≠ x ∧ D.T x = D.T y := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D.T x).card by rw [D.counts.1 x];decide)
  obtain ⟨y,hy,hi'⟩ := D.another hi
  refine ⟨y,hy,eq_of_subset_of_card_le ?_ (by rw [D.counts.1 x,D.counts.1 y])⟩
  intro j hj
  obtain ⟨z,hz,hj'⟩ := D.another hj
  rwa [D.unique_partner hy hz hi hi' hj hj']

theorem triple : ∃ a b c d e, Pent a b c d e ∧ D.S b c = D.S d e ∧
    (D.S b c).card = 3 := by
  let x : Edge := ⟨(0,1),by decide⟩
  obtain ⟨y,hy,he⟩ := D.pair x
  have n := D.counts.1 x
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D.T x).card by rw [n];decide)
  obtain ⟨h1,h2,h3,h4⟩ := D.apart hy.symm hi (he ▸ hi)
  obtain ⟨a,p⟩ := complete x.property.ne h1 h2 h3 h4 y.property.ne
  exact ⟨a,_,_,_,_,p,he,n⟩

end Family

end Five

end SparseWH
