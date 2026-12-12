import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Hollow

variable {V : Type} [Fintype V] {M : Mat V}

/-- The nonzero positions in a row of a symmetric matrix. -/
def N (M : Mat V) (x : V) := univ.filter fun y => M x y ≠ 0

def Closed (M : Mat V) (A : Finset V) := ∀ x ∈ A, N M x ⊆ A

structure Model (M : Mat V) : Prop where
  good : Good M
  zero : ∀ x, M x x = 0
  small : Sparse 3 M

@[simp] theorem mem (x y : V) : y ∈ N M x ↔ M x y ≠ 0 := by simp [N]

namespace Model

variable (h : Model M)

include h

theorem flip {x y : V} (hx : x ∈ N M y) : y ∈ N M x := by
  rw [mem,h.good.symm]
  exact (mem _ _).mp hx

theorem ne {x y : V} (hx : x ∈ N M y) : x ≠ y := by
  rintro rfl
  exact (mem _ _).mp hx (h.zero _)

theorem bound (x : V) : (N M x).card ≤ 3 := by
  simpa only [width_card] using h.small x

theorem pos (x : V) : 0 < (N M x).card := by
  have he := h.good.gram x x
  rw [pick_yes rfl] at he
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (he.symm ▸ (one_ne_zero : (1:ℂ) ≠ 0))
  exact card_pos.mpr ⟨y,(mem _ _).mpr (fun e => hy (by simp [e]))⟩

/-- Two distinct rows cannot share just one occupied position. -/
theorem square {a b v : V} (hab : a ≠ b) (ha : v ∈ N M a) (hb : v ∈ N M b) :
    ∃ x ∈ N M a, x ∈ N M b ∧ x ≠ v := by
  by_contra! h'
  have he := h.good.gram a b
  rw [pick_no hab,sum_eq_single v] at he
  · exact (mul_ne_zero ((mem _ _).mp ha) ((map_ne_zero _).mpr ((mem _ _).mp hb))) he
  · intro x _ hne
    by_cases hx : x ∈ N M a
    · have hxb : x ∉ N M b := fun he => hne (h' x hx he)
      simp [not_ne_iff.mp (mt (mem _ _).mpr hxb)]
    simp [not_ne_iff.mp (mt (mem _ _).mpr hx)]
  simp

/-- The neighbors of a degree-two vertex have identical support. -/
theorem twins {v a b : V} (hN : N M v = {a,b}) : N M a = N M b := by
  have oneway {c d : V} (he : N M v = {c,d}) : N M c ⊆ N M d := by
    intro x hx
    by_cases he' : x=v
    · subst x
      exact h.flip (by simp [he])
    obtain ⟨y,hy,hv,hne⟩ := h.square he' (h.flip hx) (by simp [he])
    have hd : y=d := by simpa [he,hne] using hv
    subst y
    exact h.flip hy
  exact Subset.antisymm (oneway hN) (oneway (hN.trans (pair_comm _ _)))

theorem full {v a b c : V} (ha : a ∈ N M v) (hb : b ∈ N M v) (hc : c ∈ N M v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    N M v = {a,b,c} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  rw [card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]
  exact h.bound v

end Model

end Hollow

end SparseWH
