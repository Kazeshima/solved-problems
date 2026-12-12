import NextMoment.Skeleton

/-! How minimality limits the number of pieces at a vertex. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

/-- A union of components after removing u. -/
def Apart (G : Cover V E I) (D : Finset E) (u : V) (p : V → Prop) :=
  ∀ i ∈ D, G.l i ≠ u → G.r i ≠ u → (p (G.l i) ↔ p (G.r i))

structure Branch (G : Cover V E I) (U : Finset V) (D : Finset E) (u : V)
    (p : V → Prop) : Prop where
  cut : G.Apart D u p
  keep : ¬ p u
  root : ¬ p G.a
  elem : ∃ v ∈ U, p v

variable {p q : V → Prop}

theorem Apart.extend (h : G.Apart D u p) (hkeep : ¬p u)
    (hg : ∀ i ∈ D, ¬p (G.l i) → ¬p (G.r i) → (q (G.l i) ↔ q (G.r i)))
    [DecidablePred p] :
    ∀ i ∈ D, (if p (G.l i) then q u else q (G.l i)) ↔
      (if p (G.r i) then q u else q (G.r i)) := by
  intro i hi
  by_cases hl : p (G.l i) <;> by_cases hr : p (G.r i)
  · simp [hl,hr]
  · have he : G.r i = u := by
      by_contra hn
      have hl' : G.l i ≠ u := by intro e; exact hkeep (e ▸ hl)
      exact hr ((h i hi hl' hn).mp hl)
    simp [hl,hr,← he]
  · have he : G.l i = u := by
      by_contra hn
      have hr' : G.r i ≠ u := by intro e; exact hkeep (e ▸ hr)
      exact hl ((h i hi hn hr').mpr hr)
    simp [hl,hr,← he]
  · simpa [hl,hr] using hg i hi hl hr

theorem Branch.solve (b : G.Branch U D u p) (h : G.Failed U D) (hm : G.Minimum U) :
    ∃ f : V → I, f G.a = G.x ∧
      ∀ i ∈ D, ¬p (G.l i) → ¬p (G.r i) → f (G.r i) = G.lift i (f (G.l i)) := by
  classical
  let W := U.filter (fun v => ¬p v)
  let L := D.filter (fun i => ¬p (G.l i) ∧ ¬p (G.r i))
  have small : W.card < U.card := by
    obtain ⟨v,hv,hp⟩ := b.elem
    exact card_lt_card ((ssubset_iff_of_subset (show W ⊆ U from filter_subset ..)).mpr
      ⟨v,hv,fun h => (mem_filter.mp h).2 hp⟩)
  have ok : G.On W L := by
    intro i hi
    obtain ⟨hd,hl,hr⟩ := mem_filter.mp hi
    exact ⟨mem_filter.mpr ⟨(h.edges i hd).1,hl⟩,mem_filter.mpr ⟨(h.edges i hd).2,hr⟩⟩
  have hc : G.Conn W L := by
    intro f hf v hv
    have e := b.cut.extend (q := f) b.keep (fun i hi hl hr =>
      hf i (mem_filter.mpr ⟨hi,hl,hr⟩))
    obtain ⟨hv',hn⟩ := mem_filter.mp hv
    have H := h.conn (fun t => if p t then f u else f t) e v hv'
    simpa [b.root,hn] using H
  obtain ⟨f,hf⟩ := hm.solve small (mem_filter.mpr ⟨h.root,b.root⟩) ok hc
  exact ⟨f,hf.1,fun i hi hl hr => hf.2 _ (mem_filter.mpr ⟨hi,hl,hr⟩)⟩

theorem Branch.overlap (b : G.Branch U D u p) (c : G.Branch U D u q)
    (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U) :
    ∃ v ∈ U, p v ∧ q v := by
  classical
  by_contra! hd
  obtain ⟨f,hf,hf'⟩ := b.solve h hm
  obtain ⟨g,hg,hg'⟩ := c.solve h hm
  have both : G.Apart D u (fun v => p v ∨ q v) := by
    intro i hi hl hr
    exact or_congr (b.cut i hi hl hr) (c.cut i hi hl hr)
  have eq : f u = g u := by
    have ee := both.extend (q := fun v => f v = g v) (not_or.mpr ⟨b.keep,c.keep⟩)
      (by
        intro i hi ha hb
        obtain ⟨hl,hl'⟩ := not_or.mp ha
        obtain ⟨hr,hr'⟩ := not_or.mp hb
        dsimp
        rw [hf' i hi hl hr,hg' i hi hl' hr',(G.lift i).injective.eq_iff])
    have he := h.conn (fun v => if p v ∨ q v then f u = g u else f v = g v) ee u hu
    simpa [b.root,c.root,hf,hg] using he
  apply h.clash (fun v => if p v then g v else f v)
  refine ⟨by simp [b.root,hf],fun i hi => ?_⟩
  have hl := hd _ (h.edges i hi).1
  have hr := hd _ (h.edges i hi).2
  by_cases pl : p (G.l i) <;> by_cases pr : p (G.r i)
  · simp only [pl,pr,if_true]
    exact hg' i hi (hl pl) (hr pr)
  · have el : G.l i ≠ u := by intro e; exact b.keep (e ▸ pl)
    have er : G.r i = u := by
      by_contra he
      exact pr ((b.cut i hi el he).mp pl)
    have e := hg' i hi (hl pl) (by rw [er]; exact c.keep)
    simp only [pl,pr,if_false,if_true]
    rwa [er,eq,← er]
  · have er : G.r i ≠ u := by intro e; exact b.keep (e ▸ pr)
    have el : G.l i = u := by
      by_contra he
      exact pl ((b.cut i hi he er).mpr pr)
    have e := hg' i hi (by rw [el]; exact c.keep) (hr pr)
    simp only [pl,pr,if_false,if_true]
    rwa [el,eq,← el]
  · simp only [pl,pr,if_false]
    exact hf' i hi pl pr

theorem Branch.le (b : G.Branch U D u p) (c : G.Branch U D u q)
    (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U) :
    ∀ v ∈ U, p v → q v := by
  intro v hv hp
  by_contra hq
  have b' : G.Branch U D u (fun z => p z ∧ ¬q z) :=
    ⟨fun i hi hl hr => and_congr (b.cut i hi hl hr) (not_congr (c.cut i hi hl hr)),
     fun t => b.keep t.1,fun t => b.root t.1, v,hv,hp,hq⟩
  obtain ⟨_,_,⟨_,hn⟩,hy⟩ := b'.overlap c h hm hu
  exact hn hy

end Cover
end
end NextMoment
