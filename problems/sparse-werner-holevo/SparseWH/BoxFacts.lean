import SparseWH.Corner

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

theorem Box.BD (h : D.Box i a b c d e) : i ∈ D.S b d := by
  rw [← D.bind,h.left]
  simp

theorem Box.BE (h : D.Box i a b c d e) : i ∈ D.S b e := by
  rw [← D.bind,h.left]
  simp

theorem Box.CD (h : D.Box i a b c d e) : i ∈ D.S c d := by
  rw [← D.bind,h.right]
  simp

theorem Box.CE (h : D.Box i a b c d e) : i ∈ D.S c e := by
  rw [← D.bind,h.right]
  simp

theorem Box.miss (h : D.Box i a b c d e) : i ∉ D.S b c := by
  rw [← D.bind,h.left]
  simp [h.cd,h.ce]

theorem Box.isolate (h : D.Box i a b c d e) : D.HasBox i a := ⟨b,c,d,e,h⟩

theorem HasBox.center (h : D.HasBox i a) : D.N i a = {a} := by
  obtain ⟨_,_,_,_,p⟩ := h
  exact p.center

theorem HasBox.alone (h : D.HasBox i a) : i ∈ D.S a a := by
  rw [← D.bind,h.center]
  simp

theorem HasBox.miss (h : D.HasBox i a) (ab : a ≠ b) : i ∉ D.S a b := by
  rw [← D.bind,h.center]
  simp [Ne.symm ab]

theorem HasBox.other {x : V} (h : D.HasBox i a) (ax : a ≠ x) :
    ∃ b c, b≠c ∧ b≠x ∧ c≠x ∧ i ∈ D.S x b ∧ i ∈ D.S x c := by
  obtain ⟨b,c,d,e,p⟩ := h
  rcases p.all x with rfl|rfl|rfl|rfl|rfl
  · exact (ax rfl).elim
  · exact ⟨d,e,p.de,p.bd.symm,p.be.symm,p.BD,p.BE⟩
  · exact ⟨d,e,p.de,p.cd.symm,p.ce.symm,p.CD,p.CE⟩
  · exact ⟨b,c,p.bc,p.bd,p.cd,D.change_side p.BD,D.change_side p.CD⟩
  exact ⟨b,c,p.bc,p.be,p.ce,D.change_side p.BE,D.change_side p.CE⟩

theorem HasBox.unique (h : D.HasBox i a) (h' : D.HasBox i b) : a=b := by
  by_contra hab
  obtain ⟨x,_,_,hx,_,he,_⟩ := h.other hab
  exact h'.miss hx.symm he

theorem HasBox.is_not_matching (h : D.HasBox i a) : ¬ D.Matching i := by
  obtain ⟨b,c,d,e,p⟩ := h
  exact fun hi => p.de (hi p.bd p.be p.BD p.BE)

/-- The three vertices other than the hole and one chosen vertex
    induce a path of length two. -/
theorem one_more (D : Family) (p : Pent a b c d e) (h : D.HasBox i e)
    (hbc : i ∈ D.S b c) :
    (i ∈ D.S b d ∧ i ∉ D.S c d) ∨ (i ∈ D.S c d ∧ i ∉ D.S b d) := by
  have hn : i ∈ D.S b d ∨ i ∈ D.S c d := by
    obtain ⟨x,y,hxy,hx,hy,hx',hy'⟩ := h.other p.de.symm
    by_contra! h'
    have r (z : V) (hz : z ≠ d) (he : i ∈ D.S d z) : z=a := by
      have hh := D.change_side he
      rcases p.all z with rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact (h'.1 hh).elim
      · exact (h'.2 hh).elim
      · exact (hz rfl).elim
      exact (h.miss p.de.symm hh).elim
    exact hxy ((r x hx hx').trans (r y hy hy').symm)
  have he (hd : i ∈ D.S b d) (hc : i ∈ D.S c d) : False := by
    obtain ⟨u,v,q⟩ := D.corner p.bd.symm p.cd.symm p.bc (D.change_side hd) (D.change_side hc)
    exact (q.exchange).miss hbc
  exact hn.elim (fun h => Or.inl ⟨h,he h⟩) (fun h => Or.inr ⟨h,fun k => he k h⟩)

end Family

end Five

end SparseWH
