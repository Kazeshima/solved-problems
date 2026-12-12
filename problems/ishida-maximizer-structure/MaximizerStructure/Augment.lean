import MaximizerStructure.Vectors

/-!
Insert any collection of missing offers before a sole terminal bid.
The winning partners are unchanged. Each insertion adds one event and
at least one state. In particular the missed offers of a sole bidder
give a lower bound on the deficit from the unrestricted maximum.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {f : Event n} {T : History n}

/-- All missing destinations in a specified set can be inserted.
The implementation takes them in some order. -/
theorem Sole.extend (hs : Sole T f) (ht : I.Terminal T) (A : Finset (Agent n))
    (hm : ∀ t ∈ A, (f.1,t) ∉ T) :
    ∃ J : Market n, ∃ U, U = T ∪ A.image (fun t => (f.1,t)) ∧
      J.Terminal U ∧ Sole U f ∧ J.held U = I.held T ∧
      I.vectors ⊆ J.vectors ∧ U.card = T.card + A.card ∧ I.states.card + A.card ≤ J.states.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨I,T,by simp,ht,hs,rfl,Subset.rfl,by simp,by simp⟩
  | @insert t A hn ih =>
    obtain ⟨J,U,heq,hu,hf,hmatch,hvec,hcnt,hgain⟩ :=
      ih (fun s h => hm s (mem_insert_of_mem h))
    let g : Event n := (f.1,t)
    have hg : g ∉ U := by
      rw [heq]
      intro h
      rcases mem_union.mp h with h | h
      · exact hm t (mem_insert_self _ _) h
      · obtain ⟨s,hs',he⟩ := mem_image.mp h
        have hst : s = t := congrArg Prod.snd he
        exact hn (hst ▸ hs')
    have move : J.Move U f g := ⟨hu,hf.held J,hg,rfl⟩
    have safe := hf.safe hu g.2
    refine ⟨J.insertOffer f g,insert g U,?_,move.terminal safe,hf.remains move.diff,
      (move.matching safe).trans hmatch,hvec.trans (move.vectors_strict hf).1,?_,?_⟩
    · rw [heq,image_insert,union_insert]
    · rw [card_insert_of_not_mem hg,card_insert_of_not_mem hn,hcnt,Nat.add_assoc]
    · rw [card_insert_of_not_mem hn]
      have := move.growth safe
      omega

/-- Turn the sole bidder into a full row without changing the final
matching. The exact terminal history and the state gain are certified. -/
theorem Sole.complete (hs : Sole T f) (ht : I.Terminal T) :
    ∃ J : Market n, ∃ U, J.Terminal U ∧ T ⊆ U ∧ J.held U = I.held T ∧
      Sole U f ∧ Exhausts U f.1 ∧ I.vectors ⊆ J.vectors ∧ U.card + pointers T f.1 = T.card + n ∧
      I.states.card + n ≤ J.states.card + pointers T f.1 := by
  let row := T.filter (fun a => a.1 = f.1)
  let R := row.image Prod.snd
  have hr : R.card = pointers T f.1 := by
    refine card_image_of_injOn ?_
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  let A := univ \ R
  have ha : A.card + pointers T f.1 = n := by
    rw [← hr]
    rw [show A = univ \ R from rfl,card_sdiff (subset_univ R)]
    have hle := card_le_univ R
    rw [card_univ,Fintype.card_fin]
    rw [Fintype.card_fin] at hle
    omega
  have hm : ∀ t ∈ A, (f.1,t) ∉ T := by
    intro t h ht'
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨(f.1,t),mem_filter.mpr ⟨ht',rfl⟩,rfl⟩)
  obtain ⟨J,U,heq,hu,hf,hmatch,hvec,hcnt,hgain⟩ := hs.extend ht A hm
  have hsub : T ⊆ U := by rw [heq]; exact subset_union_left
  refine ⟨J,U,hu,hsub,hmatch,hf,?_,hvec,by omega,by omega⟩
  intro t
  by_cases h : t ∈ R
  · obtain ⟨⟨p,s⟩,he,hst⟩ := mem_image.mp h
    obtain ⟨h0,hp⟩ := mem_filter.mp he
    exact hsub ((show (p,s) = (f.1,t) from Prod.ext hp hst) ▸ h0)
  · rw [heq]
    exact mem_union.mpr (.inr (mem_image.mpr ⟨t,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩))

/-- Every market can be enlarged to a doubly prime market with the
same terminal matching and no lost counter vectors. -/
theorem Terminal.prime_extension (ht : I.Terminal T) (hn : 0 < n) :
    ∃ J : Market n, ∃ U, J.Terminal U ∧ T ⊆ U ∧ J.held U = I.held T ∧
      J.DoublyPrime ∧ I.vectors ⊆ J.vectors ∧
      I.states.card + U.card ≤ J.states.card + T.card := by
  obtain ⟨_,hs⟩ := ht.sole_exists hn
  obtain ⟨J,U,hu,hsub,he,_,hp,hv,hk,hg⟩ := hs.complete ht
  exact ⟨J,U,hu,hsub,he,doublyPrime_iff.mpr (hp.prime hu),hv,by omega⟩

end StableMatching.Market
