import SparseWH.BoxAlign

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

theorem Box.no_second_hole (p : D.Box i a b c d e) (h : D.HasBox j e) : False := by
  have pe : Pent e b c d a :=
    ⟨p.be.symm,p.ce.symm,p.de.symm,p.ae.symm,p.bc,p.bd,p.ab.symm,p.cd,p.ac.symm,p.ad.symm⟩
  have q := h.align pe (p.shared h)
  have he (k : Idx) (hk : k ∈ D.S b c) : Complex.normSq (D.U k a e) = 1 := by
    rcases D.matching_or_box k with hm|⟨x,hx⟩
    · rcases choices p.toPent hm hk (p.blocks hm hk) with ⟨hd,_⟩|⟨_,he⟩
      · rcases choices pe hm hk (q.blocks hm hk) with ⟨h',_⟩|⟨h',_⟩
        · exact (p.ae (hm p.ad.symm p.de (D.change_side hd) (D.change_side h'))).elim
        exact (p.de (hm p.ad p.ae hd (D.change_side h'))).elim
      exact he
    exact (p.ae ((p.only hx hk).symm.trans (q.only hx hk))).elim
  have := D.few p.ae _ he
  have := D.enough p.bc
  omega

theorem Box.common (p : D.Box i a b c d e) {x : V} (h : D.HasBox j x) : x=a := by
  rcases p.all x with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact ((p.exchange D).reverse.no_second_hole h).elim
  · exact ((p.exchange D).no_second_hole h).elim
  · exact (p.reverse.no_second_hole h).elim
  exact (p.no_second_hole h).elim

theorem Box.whole (p : D.Box i a b c d e) (j : Idx) :
    D.Matching j ∨ D.HasBox j a := by
  rcases D.matching_or_box j with h|⟨x,hx⟩
  · exact Or.inl h
  exact Or.inr ((p.common hx) ▸ hx)

theorem Box.repeat_support (p : D.Box i a b c d e) :
    ∃ j, j ≠ i ∧ D.Box j a b c d e := by
  have hu : ¬ Same b d b e := by simp [Same,p.de,p.be]
  obtain ⟨j,hj,hbd,hbe⟩ := D.together hu p.BD p.BE
  obtain ⟨x,y,q⟩ := D.corner p.bd p.be p.de hbd hbe
  have hx := p.common q.isolate
  subst x
  have hcy : c=y := by
    rcases q.all c with h|h|h|h|h
    · exact (p.ac h.symm).elim
    · exact (p.bc h.symm).elim
    · exact h
    · exact (p.cd h).elim
    exact (p.ce h).elim
  subst y
  exact ⟨j,hj,q⟩

end Family

end Five

end SparseWH
