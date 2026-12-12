import NextMoment.Sparse

/-! A nontrivial split at the root forces a minimum witness with two root edges. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {p : V → Prop} {S : Finset E}

def Cyclic (G : Cover V E I) (U : Finset V) (D : Finset E) :=
  ∃ L ⊆ D, G.Failed U L ∧ L.card = U.card ∧ G.adjusted L G.a = 3

theorem Apart.root_eq (hp : G.Apart D G.a p) (h : G.Failed U D) (hm : G.Minimum U)
    {v w} (hv : v ∈ U) (hw : w ∈ U) (vn : v ≠ G.a) (wn : w ≠ G.a) :
    p v ↔ p w := by
  by_contra hn
  let q (y : V) := (p y ↔ p v)
  have cut : G.Apart D G.a q := fun i hi hl hr => iff_congr (hp i hi hl hr) Iff.rfl
  have b : G.Branch U D G.a (fun y => y ≠ G.a ∧ q y) :=
    ⟨fun i hi hl hr => and_congr (iff_of_true hl hr) (cut i hi hl hr),
      fun z => z.1 rfl,fun z => z.1 rfl,v,hv,vn,Iff.rfl⟩
  have c : G.Branch U D G.a (fun y => y ≠ G.a ∧ ¬q y) :=
    ⟨fun i hi hl hr => and_congr (iff_of_true hl hr) (not_congr (cut i hi hl hr)),
      fun z => z.1 rfl,fun z => z.1 rfl,w,hw,wn,fun t => hn t.symm⟩
  obtain ⟨_,_,⟨_,x⟩,_,y⟩ := b.overlap c h hm h.root
  exact y x

theorem Apart.stars (hp : G.Apart D G.a p) (h : G.Failed U D) (hm : G.Minimum U)
    {i j} (hi : i ∈ G.star D G.a) (hj : j ∈ G.star D G.a) :
    (p (G.l i) ↔ p (G.r i)) ↔ (p (G.l j) ↔ p (G.r j)) := by
  obtain ⟨hi,hi'⟩ := mem_star.mp hi
  obtain ⟨hj,hj'⟩ := mem_star.mp hj
  obtain ⟨il,ir⟩ := h.edges i hi
  obtain ⟨jl,jr⟩ := h.edges j hj
  rcases hi' with ei|ei <;> rcases hj' with ej|ej
  · have := hp.root_eq h hm ir jr ((G.loopless i).symm.trans_eq ei)
      ((G.loopless j).symm.trans_eq ej)
    rw [ei,ej,this]
  · have := hp.root_eq h hm ir jl ((G.loopless i).symm.trans_eq ei)
      ((G.loopless j).trans_eq ej)
    rw [ei,ej,this]
    exact iff_comm
  · have := hp.root_eq h hm il jr ((G.loopless i).trans_eq ei)
      ((G.loopless j).symm.trans_eq ej)
    rw [ei,ej,this]
    exact iff_comm
  · have := hp.root_eq h hm il jl ((G.loopless i).trans_eq ei)
      ((G.loopless j).trans_eq ej)
    rw [ei,ej,this]

theorem root_connected (h : G.Failed U D) (hm : G.Minimum U)
    (hs : S ⊆ G.star D G.a) (hi : e ∈ G.star D G.a) (hn : e ∉ S) :
    G.Conn U (D \ S) := by
  intro p hp
  have away : G.Apart D G.a p := by
    intro i hi hl hr
    exact hp i (mem_sdiff.mpr ⟨hi,fun hh => (mem_star.mp (hs hh)).2.elim hl hr⟩)
  apply h.conn
  intro j hj
  by_cases ht : j ∈ S
  · exact (away.stars h hm hi (hs ht)).mp (hp _ (mem_sdiff.mpr ⟨(mem_star.mp hi).1,hn⟩))
  · exact hp j (mem_sdiff.mpr ⟨hj,ht⟩)

theorem root_skeleton (h : G.Failed U D) (hm : G.Minimum U)
    (hs : S ∈ G.options D G.a) (h0 : S ≠ ∅) (h1 : S ≠ G.star D G.a) :
    G.Cyclic U D := by
  obtain ⟨sub,ok⟩ := mem_options.mp hs
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ G.star D G.a ⊆ S from
    fun t => h1 (Subset.antisymm sub t))
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h0
  rcases ok with ⟨p,hp⟩|⟨f,z,hf⟩
  · have eq := (hp.apart sub).stars h hm hi (sub hj)
    exact False.elim ((hp.edges j (mem_star.mp (sub hj)).1).mp
      (eq.mp ((hp.edges i (mem_star.mp hi).1).mpr hn)) hj)
  have hc := root_connected h hm sub hi hn
  obtain ⟨T,ht,hc',hn'⟩ := hc.spanning h.root (h.edges.mono sdiff_subset)
  have he : G.Section T f :=
    ⟨hf.root,fun k hk => by
      obtain ⟨hd,hno⟩ := mem_sdiff.mp (ht hk)
      simpa [site,hno] using hf.edges k hd⟩
  obtain ⟨jd,jt⟩ := mem_star.mp (sub hj)
  have bad : f (G.r j) ≠ G.lift j (f (G.l j)) := by
    intro hy
    have ne := hf.ne h
    have eq := hf.edges j jd
    rcases jt with el|er
    · have er := (G.loopless j).symm.trans_eq el
      simp only [site,el,er,hj,and_self,if_true,false_and,if_false] at eq
      rw [el] at hy
      exact ne ((G.lift j).injective (hy.symm.trans eq))
    · have el := (G.loopless j).trans_eq er
      simp only [site,el,er,hj,and_self,if_true,false_and,if_false] at eq
      rw [er] at hy
      exact ne (hy.trans eq.symm)
  have hs' : insert j T ⊆ D := insert_subset_iff.mpr ⟨jd,ht.trans sdiff_subset⟩
  have hl : G.Failed U (insert j T) := by
    refine ⟨h.root,h.edges.mono hs',hc'.mono (subset_insert ..),?_⟩
    intro g hg
    have eq := hc'.unique he (hg.mono (subset_insert ..))
    apply bad
    rw [eq _ (h.edges j jd).1,eq _ (h.edges j jd).2]
    exact hg.2 j (mem_insert_self ..)
  have jn : j ∉ T := fun ht' => (mem_sdiff.mp (ht ht')).2 hj
  have size := (card_insert_of_not_mem jn).trans hn'
  refine ⟨insert j T,hs',hl,size,?_⟩
  have le := adjusted_max hl hm h.root size
  have exists_touch : (G.star T G.a).Nonempty := by
    by_contra ht0
    obtain ⟨v,hv,hv'⟩ := h.large G.a
    apply hv'
    apply (hc' (· = G.a) _ v hv).mp rfl
    intro k hk
    exact iff_of_false (fun he => ht0 ⟨k,mem_star.mpr ⟨hk,Or.inl he⟩⟩)
       (fun he => ht0 ⟨k,mem_star.mpr ⟨hk,Or.inr he⟩⟩)
  obtain ⟨t,htt⟩ := exists_touch
  have ge : 1 < (G.star (insert j T) G.a).card := one_lt_card.mpr
    ⟨j,mem_star.mpr ⟨mem_insert_self ..,jt⟩,t,star_mono (subset_insert ..) htt,
     fun hjt => jn (hjt ▸ (mem_star.mp htt).1)⟩
  simp only [adjusted,if_true] at le ⊢
  omega

theorem acyclic_root (h : G.Failed U D) (hm : G.Minimum U) (hn : ¬ G.Cyclic U D) :
    (G.options D G.a).card ≤ 2 := by
  have hs : G.options D G.a ⊆ {∅, G.star D G.a} := by
    intro S hS
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr fun h0 => Classical.byContradiction
      (fun h1 => hn (root_skeleton h hm hS h0 h1))
  have le := card_le_card hs
  exact le.trans (card_le_two)


end Cover
end
end NextMoment
