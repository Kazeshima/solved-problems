import NextMoment.Network

/-! A spanning witness with as many edges as vertices. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

/-- Extend across one edge incident to a fresh vertex. -/
theorem Section.attach {f : V → I} (h : G.Section L f) (ho : G.On W L) (hr : G.a ∈ W)
    (hu : u ∉ W) (he : G.Touch u e) : ∃ g, G.Section (insert e L) g := by
  let z := if G.r e = u then G.lift e (f (G.l e)) else (G.lift e).symm (f (G.r e))
  let g := fun t => if t = u then z else f t
  have same (t : V) (ht : t ∈ W) : g t = f t := if_neg (by rintro rfl; exact hu ht)
  refine ⟨g,(same _ hr).trans h.1,fun i hi => ?_⟩
  rcases mem_insert.mp hi with rfl | hi
  · rcases he with hl | hr'
    · have hne := (G.loopless i).symm
      rw [hl] at hne
      simp [g,z,hl,hne]
    · have hne := G.loopless i
      rw [hr'] at hne
      simp [g,z,hr',hne]
  · rw [same _ (ho i hi).1,same _ (ho i hi).2]
    exact h.2 i hi

private def TreeAt (G : Cover V E I) (D : Finset E) (W : Finset V) :=
  G.a ∈ W ∧ ∃ L ⊆ D, G.On W L ∧ G.Conn W L ∧ L.card + 1 = W.card ∧ ∃ f, G.Section L f

private theorem TreeAt.extend (h : G.TreeAt D W) (he : e ∈ D)
    (hu : u ∉ W) (hb : G.l e = u ∧ G.r e ∈ W ∨ G.r e = u ∧ G.l e ∈ W) :
    G.TreeAt D (insert u W) := by
  obtain ⟨ha,L,hs,ho,hc,hsize,f,hf⟩ := h
  have hu' : G.Touch u e := hb.imp And.left And.left
  have hl : e ∉ L := by
    intro ht
    rcases hb with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hu (ho e ht).1
    · exact hu (ho e ht).2
  refine ⟨mem_insert_of_mem ha,insert e L,insert_subset_iff.mpr ⟨he,hs⟩,?_,?_,?_,
    hf.attach ho ha hu hu'⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rcases hb with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact ⟨mem_insert_self ..,mem_insert_of_mem h⟩
      · exact ⟨mem_insert_of_mem h,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ho j hj).1,mem_insert_of_mem (ho j hj).2⟩
  · intro p hp v hv
    have old := hc p (fun j hj => hp _ (mem_insert_of_mem hj))
    rcases mem_insert.mp hv with rfl | ht
    · have step := hp e (mem_insert_self ..)
      rcases hb with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact (old _ h).trans step.symm
      · exact (old _ h).trans step
    · exact old v ht
  · rw [card_insert_of_not_mem hl,card_insert_of_not_mem hu,hsize]

private theorem Conn.tree (h : G.Conn U D) (hr : G.a ∈ U) (ho : G.On U D) : G.TreeAt D U := by
  classical
  let F := U.powerset.filter (G.TreeAt D)
  have init : G.TreeAt D {G.a} := by
    refine ⟨mem_singleton_self _,∅,empty_subset _,?_,?_,by simp,fun _ => G.x,rfl,?_⟩
    · intro i hi
      simp at hi
    · intro p hp v hv
      rw [mem_singleton.mp hv]
    · intro i hi
      simp at hi
  obtain ⟨W,hw,hm⟩ := exists_max_image F card
    ⟨{G.a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr),init⟩⟩
  obtain ⟨hs,ht⟩ := mem_filter.mp hw
  have sub := mem_powerset.mp hs
  have no (u : V) (hu : u ∈ U) (hna : u ∉ W) (e : E) (he : e ∈ D)
      (hp : G.l e = u ∧ G.r e ∈ W ∨ G.r e = u ∧ G.l e ∈ W) : False := by
    have le := hm (insert u W) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hu,sub⟩),ht.extend he hna hp⟩)
    rw [card_insert_of_not_mem hna] at le
    omega
  have whole : U ⊆ W := by
    have he : ∀ i ∈ D, G.l i ∈ W ↔ G.r i ∈ W := by
      intro i hi
      constructor
      · intro hl
        by_contra hn
        exact no _ (ho i hi).2 hn i hi (Or.inr ⟨rfl,hl⟩)
      · intro hr
        by_contra hn
        exact no _ (ho i hi).1 hn i hi (Or.inl ⟨rfl,hr⟩)
    exact fun v hv => (h (· ∈ W) he v hv).mp ht.1
  rwa [Subset.antisymm whole sub]

theorem Conn.spanning (h : G.Conn U D) (hr : G.a ∈ U) (ho : G.On U D) :
    ∃ T ⊆ D, G.Conn U T ∧ T.card + 1 = U.card := by
  obtain ⟨_,T,hs,_,hc,hn,_⟩ := h.tree hr ho
  exact ⟨T,hs,hc,hn⟩

theorem Failed.skeleton (h : G.Failed U D) :
    ∃ L ⊆ D, G.Failed U L ∧ L.card = U.card := by
  obtain ⟨ha,T,hs,ho,hc,hn,f,hf⟩ := h.conn.tree h.root h.edges
  have hex : ∃ i ∈ D, f (G.r i) ≠ G.lift i (f (G.l i)) := by
    by_contra! hno
    exact h.clash f ⟨hf.1,hno⟩
  obtain ⟨i,hi,hne⟩ := hex
  have hsub := insert_subset_iff.mpr ⟨hi,hs⟩
  refine ⟨insert i T,hsub,⟨ha,h.edges.mono hsub,hc.mono (subset_insert ..),?_⟩,?_⟩
  · intro g hg
    have eq := hc.unique hf (hg.mono (subset_insert ..))
    apply hne
    rw [eq _ (h.edges i hi).1,eq _ (h.edges i hi).2]
    exact hg.2 i (mem_insert_self ..)
  · rw [card_insert_of_not_mem (fun he => hne (hf.2 i he)),hn]

end Cover
end
end NextMoment
