import SparseWH.PairBlock

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Hollow

variable {V : Type} [Fintype V] {M : Mat V}

namespace Model

variable (h : Model M)

include h

theorem mass {W : Finset V} {x : V} (hx : N M x ⊆ W) :
    ∑ y ∈ W, M x y * conj (M x y) = 1 := by
  rw [← pick_yes (rfl : x=x), ← h.good.gram]
  refine sum_subset (subset_univ W) fun y _ hy => ?_
  have hxy : y ∉ N M x := mt (fun ey => hx ey) hy
  simp [not_ne_iff.mp (mt (mem _ _).mpr hxy)]

theorem balanced {A B : Finset V} (ha : ∀ x ∈ A, N M x ⊆ B) (hb : ∀ x ∈ B, N M x ⊆ A) :
    A.card = B.card := by
  have ha' : ∑ x ∈ A, ∑ y ∈ B, M x y * conj (M x y) = A.card := by
    rw [sum_congr rfl fun x hx => h.mass (ha x hx)]
    simp
  have hb' : ∑ y ∈ B, ∑ x ∈ A, M y x * conj (M y x) = B.card := by
    rw [sum_congr rfl fun y hy => h.mass (hb y hy)]
    simp
  apply Nat.cast_injective (R := ℂ)
  rw [← ha',← hb',sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [h.good.symm x y]

/-- Every closed subset containing a degree-two row has a smaller closed
    subset obtained by removing an even, nonempty block. -/
theorem smaller {S : Finset V} {v : V} (hs : Closed M S)
    (hv : v ∈ S) (hd : (N M v).card=2) :
    ∃ T : Finset V, Closed M T ∧ T.card < S.card ∧ S.card%2 = T.card%2 := by
  obtain ⟨a,b,hab,hN⟩ := card_eq_two.mp hd
  obtain ⟨B,hdis,hf,hg⟩ := h.local_pair hab hN
  let W := N M a ∪ B
  have hw : Closed M W := by
    intro x hx y hy
    rcases mem_union.mp hx with ha|hb
    · exact mem_union_right _ (hf x ha hy)
    exact mem_union_left _ (hg x hb hy)
  have he : W.card = 2 * (N M a).card := by
    rw [show W=N M a ∪ B from rfl,card_union_of_disjoint hdis,h.balanced hf hg,two_mul]
  have ha : a ∈ S := hs _ hv (by simp [hN])
  have sub : W ⊆ S := by
    intro y hy
    rcases mem_union.mp hy with hx|hx
    · exact hs _ ha hx
    obtain ⟨x,hx'⟩ := card_pos.mp (h.pos y)
    exact hs x (hs _ ha (hg _ hx hx')) (h.flip hx')
  refine ⟨S \ W,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hsx,hxw⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hs _ hsx hy,fun hyw => hxw (hw y hyw (h.flip hy))⟩
  have hl := card_le_card sub
  have hp := h.pos a
  rw [card_sdiff sub]
  omega

end Model

end Hollow

end SparseWH
