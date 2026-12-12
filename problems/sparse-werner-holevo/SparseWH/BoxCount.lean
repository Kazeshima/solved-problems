import SparseWH.BoxHoles

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

def boxes (D : Family) (a : V) := univ.filter (fun i => D.HasBox i a)

theorem in_boxes (h : D.HasBox i a) : i ∈ D.boxes a := mem_filter.mpr ⟨mem_univ i,h⟩

theorem Box.count (p : D.Box i a b c d e) :
    (D.boxes a).card + ((D.S a b).card + ((D.S a c).card +
      ((D.S a d).card + (D.S a e).card))) ≤ 15 := by
  let T (x : V) := if x=a then D.boxes a else D.S a x
  have hh : Set.Pairwise (↑(univ : Finset V)) (fun x y => Disjoint (T x) (T y)) := by
    intro x _ y _ hxy
    rw [disjoint_left]
    intro j hx hy
    by_cases hxa : x=a
    · simp only [T,hxa,↓reduceIte] at hx
      have h' : y ≠ a := fun e => hxy (hxa.trans e.symm)
      rw [show T y=D.S a y from if_neg h'] at hy
      exact (mem_filter.mp hx).2.miss h'.symm hy
    rw [show T x=D.S a x from if_neg hxa] at hx
    by_cases hya : y=a
    · simp only [T,hya,↓reduceIte] at hy
      exact (mem_filter.mp hy).2.miss (Ne.symm hxa) hx
    rw [show T y=D.S a y from if_neg hya] at hy
    rcases p.whole j with hm|hb
    · exact hxy (hm (Ne.symm hxa) (Ne.symm hya) hx hy)
    exact hb.miss (Ne.symm hxa) hx
  have he := card_le_univ (univ.biUnion T)
  rw [card_biUnion hh,p.sum] at he
  simpa only [T,↓reduceIte,Ne.symm p.ab,Ne.symm p.ac,Ne.symm p.ad,Ne.symm p.ae,
    Fintype.card_fin] using he

theorem Box.at_most_three (p : D.Box i a b c d e) : (D.boxes a).card ≤ 3 := by
  have := p.count
  have := D.enough p.ab
  have := D.enough p.ac
  have := D.enough p.ad
  have := D.enough p.ae
  omega

theorem Box.no_alt (p : D.Box i a b c d e) (h : D.HasBox j a) : j ∉ D.S b c := by
  intro hc
  obtain ⟨u,hu,pu⟩ := p.repeat_support
  obtain ⟨x,y,z,w,q⟩ := h
  obtain ⟨v,hv,qv⟩ := q.repeat_support
  have hv' : v ∈ D.S b c := by
    rw [← D.bind] at hc ⊢
    rcases q.all b with rfl|rfl|rfl|rfl|rfl
    · rwa [qv.center,← q.center]
    · rwa [qv.left,← q.left]
    · rwa [qv.right,← q.right]
    · rwa [qv.low,← q.low]
    rwa [qv.high,← q.high]
  have no (x y : Idx) (hx : x ∉ D.S b c) (hy : y ∈ D.S b c) : x ≠ y :=
    fun e => hx (e.symm ▸ hy)
  have he : ({u,i,v,j} : Finset Idx) ⊆ D.boxes a :=
    insert_subset (in_boxes pu.isolate) (insert_subset (in_boxes p.isolate)
      (insert_subset (in_boxes qv.isolate) (singleton_subset_iff.mpr (in_boxes q.isolate))))
  have h4 := card_le_card he
  simp [hu,hv,no _ _ p.miss hc,no _ _ p.miss hv',no _ _ pu.miss hc,no _ _ pu.miss hv'] at h4
  have := p.at_most_three
  omega

end Family

end Five

end SparseWH
