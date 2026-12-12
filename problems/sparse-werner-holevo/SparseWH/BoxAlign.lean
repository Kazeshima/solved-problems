import SparseWH.BoxGram

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

theorem HasBox.fill (h : D.HasBox i a) (p : Pent a b c d e)
    (hbc : i ∉ D.S b c) : i ∈ D.S b d ∧ i ∈ D.S b e := by
  obtain ⟨x,y,hxy,hx,hy,hx',hy'⟩ := h.other p.ab
  have r (z : V) (hz : z ≠ b) (he : i ∈ D.S b z) : z=d ∨ z=e := by
    rcases p.all z with rfl|rfl|rfl|rfl|rfl
    · exact (h.miss p.ab (D.change_side he)).elim
    · exact (hz rfl).elim
    · exact (hbc he).elim
    · exact Or.inl rfl
    exact Or.inr rfl
  rcases r x hx hx' with rfl|rfl <;> rcases r y hy hy' with rfl|rfl
  · exact (hxy rfl).elim
  · exact ⟨hx',hy'⟩
  · exact ⟨hy',hx'⟩
  exact (hxy rfl).elim

theorem HasBox.align (h : D.HasBox i a) (p : Pent a b c d e)
    (hbc : i ∉ D.S b c) : D.Box i a b c d e := by
  obtain ⟨hd,he⟩ := h.fill p hbc
  obtain ⟨x,y,q⟩ := D.corner p.bd p.be p.de hd he
  have hax := h.unique q.isolate
  subst x
  have hcy : c=y := by
    rcases q.all c with h|h|h|h|h
    · exact (p.ac h.symm).elim
    · exact (p.bc h.symm).elim
    · exact h
    · exact (p.cd h).elim
    exact (p.ce h).elim
  subst y
  exact q

/-- A matching containing the omitted edge cannot have the same singleton. -/
theorem Box.blocks (p : D.Box i a b c d e) (h : D.Matching j)
    (hbc : j ∈ D.S b c) : j ∉ D.S a a := by
  intro ha
  have he := p.gram (show i ≠ j from fun r => p.miss (r.symm ▸ hbc))
  have hcb := D.change_side hbc
  rw [z_zero (D.no_double h p.bc hbc p.bd p.cd),
      z_zero (D.no_double h p.bc hbc p.be p.ce),
      z_zero (D.no_double h p.bc.symm hcb p.cd p.bd),
      z_zero (D.no_double h p.bc.symm hcb p.ce p.be)] at he
  exact z_ne p.isolate.alone ha (by simpa using he)

theorem choices (p : Pent a b c d e) (h : D.Matching i)
    (hbc : i ∈ D.S b c) (ha : i ∉ D.S a a) :
    (i ∈ D.S a d ∧ Complex.normSq (D.U i a d)=1) ∨
    (i ∈ D.S a e ∧ Complex.normSq (D.U i a e)=1) := by
  obtain ⟨x,hx,hx',hw⟩ := D.swap h ha
  rcases p.all x with rfl|rfl|rfl|rfl|rfl
  · exact (hx rfl).elim
  · exact (p.ac (h p.ab.symm p.bc (D.change_side hx') hbc)).elim
  · exact (p.ab (h p.ac.symm p.bc.symm (D.change_side hx') (D.change_side hbc))).elim
  · exact Or.inl ⟨hx',hw⟩
  exact Or.inr ⟨hx',hw⟩

end Family

end Five

end SparseWH
