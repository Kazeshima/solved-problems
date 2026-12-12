import SparseWH.BoxExclude

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

abbrev Edge := {p : V × V // p.1 < p.2}

theorem ten : Fintype.card Edge = 10 := by
  rw [Fintype.card_subtype]
  decide +kernel

namespace Family

variable (D : Family) {a b c d e : V} {i j : Idx}

def T (x : Edge) := D.S x.val.1 x.val.2
def used (i : Idx) := univ.filter (fun x => i ∈ D.T x)

theorem used_iff (i x) : x ∈ D.used i ↔ i ∈ D.T x := by simp [used]

theorem apart {x y : Edge} (h : x ≠ y) (hx : i ∈ D.T x) (hy : i ∈ D.T y) :
    x.val.1 ≠ y.val.1 ∧ x.val.1 ≠ y.val.2 ∧ x.val.2 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2 := by
  rcases x with ⟨⟨a,b⟩,hab⟩
  rcases y with ⟨⟨c,d⟩,hcd⟩
  change a < b at hab
  change c < d at hcd
  change a≠c ∧ a≠d ∧ b≠c ∧ b≠d
  change i ∈ D.S a b at hx
  change i ∈ D.S c d at hy
  have hm : D.Matching i := D.all_match i
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    subst c
    have := hm hab.ne hcd.ne hx hy
    subst d
    exact h rfl
  · intro he
    subst d
    have := hm hab.ne hcd.ne.symm hx (D.change_side hy)
    subst c
    exact lt_asymm hab hcd
  · intro he
    subst c
    have := hm hab.ne.symm hcd.ne (D.change_side hx) hy
    subst d
    exact lt_asymm hab hcd
  intro he
  subst d
  have := hm hab.ne.symm hcd.ne.symm (D.change_side hx) (D.change_side hy)
  subst c
  exact h rfl

theorem limit (i : Idx) : (D.used i).card ≤ 2 := by
  let ends (x : Edge) := ({x.val.1,x.val.2} : Finset V)
  have he : Set.Pairwise (↑(D.used i)) (fun x y => Disjoint (ends x) (ends y)) := by
    intro x hx y hy hxy
    obtain ⟨h,g,j,k⟩ := D.apart hxy ((D.used_iff _ _).mp hx) ((D.used_iff _ _).mp hy)
    simp [ends,h.symm,g.symm,j.symm,k.symm]
  have hc := card_le_univ ((D.used i).biUnion ends)
  have hh (x : Edge) : (ends x).card = 2 := card_eq_two.mpr ⟨_,_,x.property.ne,rfl⟩
  rw [card_biUnion he] at hc
  simp only [hh,sum_const,smul_eq_mul,V,Fintype.card_fin] at hc
  omega

theorem counts : (∀ x, (D.T x).card = 3) ∧ (∀ i, (D.used i).card = 2) := by
  have he : ∑ x, (D.T x).card = ∑ i, (D.used i).card := by
    simp only [used,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← card_filter]
    simp
  have hl (x : Edge) (_ : x ∈ (univ : Finset Edge)) : 3 ≤ (D.T x).card := D.enough x.property.ne
  have hu (i : Idx) (_ : i ∈ (univ : Finset Idx)) : (D.used i).card ≤ 2 := D.limit i
  have h1 := sum_le_sum hl
  have h2 := sum_le_sum hu
  have hc : Fintype.card Idx = 15 := Fintype.card_fin _
  simp only [sum_const,card_univ,ten,smul_eq_mul,hc] at h1 h2
  constructor
  · intro x
    exact ((sum_eq_sum_iff_of_le hl).mp (by simp only [sum_const,card_univ,ten,smul_eq_mul];omega) x (mem_univ x)).symm
  intro i
  exact (sum_eq_sum_iff_of_le hu).mp (by simp only [sum_const,card_univ,hc,smul_eq_mul];omega) i (mem_univ i)

end Family

end Five

end SparseWH
