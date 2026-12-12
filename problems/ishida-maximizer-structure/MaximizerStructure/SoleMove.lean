import MaximizerStructure.Essential

/-!
For a sole bidder's final offer f, no other proposal needs f as
a rejection witness. Every history can be replayed with f replaced
by g. If g's receiver was occupied we can also restore f and gain
a further state.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

theorem Sole.safe (hs : Sole T f) (ht : I.Terminal T) (t : Agent n) :
    ¬ I.EssentialBefore f t := by
  intro h
  obtain ⟨X,_,a,hx,_,_,_,_,ha,_,hfa,_⟩ := h.witness ht (hs.held I)
  exact hfa.2.ne (congrArg I.keep (hs.2 a (ht.contains hx ha) hfa.1.symm))

theorem Sole.remains (hs : Sole T f) (hne : f.2 ≠ g.2) : Sole (insert g T) f := by
  refine ⟨mem_insert_of_mem hs.1,?_⟩
  intro a ha he
  rcases mem_insert.mp ha with hg | ha
  · exact False.elim (hne (he.symm.trans (congrArg Prod.snd hg)))
  · exact hs.2 _ ha he

theorem Sole.truncate (hs : Sole T f) (ht : I.Terminal T) (hx : I.Reach X)
    (hr : I.Ready X e) : I.Ready (X.erase f) e := by
  intro a ha
  obtain ⟨ha',b,hb,hba⟩ := hr a ha
  have hn : a ≠ f := by
    intro he
    subst a
    exact (mem_held.mp (hs.held I)).2 ⟨b,ht.contains hx hb,hba⟩
  have hn' : b ≠ f := by
    intro he
    subst b
    exact hn (hs.2 a (ht.contains hx ha') hba.1.symm)
  exact ⟨mem_erase.mpr ⟨hn,ha'⟩,b,mem_erase.mpr ⟨hn',hb⟩,hba⟩

namespace Move
variable (m : I.Move T f g)
include m

theorem lower_inj : Set.InjOn (lower f g) (↑I.states : Set (History n)) := by
  intro X hx Y hy heq
  have he := congrArg (fun Z : History n => Z.image (shadow g f)) heq
  exact (decode_lower f (m.unused (mem_states.mp hx))).symm.trans
    (he.trans (decode_lower f (m.unused (mem_states.mp hy))))

theorem lower_in_states (hs : Sole T f) (hx : I.Reach X) :
    (I.insertOffer f g).Reach (lower f g X) := by
  induction hx with
  | start =>
    rw [lower,image_empty]
    exact .start
  | @step X e hx hn hr ih =>
    rw [lower,image_insert]
    have he := m.stop.contains (.step hx hn hr) (mem_insert_self _ _)
    exact append_ready ih (m.ready he (hs.truncate m.stop hx hr)
      ((erase_subset _ _).trans (m.stop.contains hx)) (erased f g X))

/-- The extra count includes every old state containing both the final
offer f and at least one proposal to the inserted receiver. -/
theorem gain (hs : Sole T f) :
    I.states.card + (I.states.filter (both f g)).card ≤
      (I.insertOffer f g).states.card := by
  let A := I.states.image (lower f g)
  let B := (I.states.filter (both f g)).image (lift f g)
  have hA : A.card = I.states.card := card_image_of_injOn m.lower_inj
  have hB : B.card = (I.states.filter (both f g)).card :=
    card_image_of_injOn (m.inj.mono (filter_subset _ _))
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro Z ha hb
    obtain ⟨X,hx,hxz⟩ := mem_image.mp ha
    obtain ⟨Y,hy,hyz⟩ := mem_image.mp hb
    rw [lift,if_pos (mem_filter.mp hy).2] at hyz
    have hz : f ∈ Z := hyz ▸ mem_insert_self _ _
    exact not_lower _ m.ne (hxz.symm ▸ hz)
  rw [← hA,← hB,← card_union_of_disjoint hd]
  apply card_le_card
  intro Z hz
  rcases mem_union.mp hz with ha | hb
  · obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact mem_states.mpr (m.lower_in_states hs (mem_states.mp hx))
  · obtain ⟨X,hx,rfl⟩ := mem_image.mp hb
    exact mem_states.mpr (m.lifted (hs.safe m.stop _) (mem_states.mp (mem_filter.mp hx).1))

end Move
end StableMatching.Market
