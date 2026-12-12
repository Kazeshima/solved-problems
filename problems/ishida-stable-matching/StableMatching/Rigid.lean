import StableMatching.Sparse
import StableMatching.Support

/-!
One initial collision leaves at most one enabled sender after all first
proposals. All such histories form a chain. Adding the first proposals
to an arbitrary history consequently identifies its set of later events
from their count alone.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {X Y T : History n} {e f : Event n}

private theorem unique_enabled (hd : (I.first.image Prod.snd).card = n-1)
    (hx : I.Reach X) (sub : I.first ⊆ X)
    (hne : e ∉ X) (he : I.Ready X e) (hnf : f ∉ X) (hf : I.Ready X f) : e = f := by
  have hall : I.first.image Prod.snd ⊆ X.image Prod.snd := image_subset_image sub
  have hsize := card_le_card hall
  rw [hd, ← held_size I] at hsize
  have hs : (I.held X).image Prod.fst ⊆ univ.erase e.1 := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_erase.mpr ⟨((hx.ready_iff hne).mp he).2 a ha, mem_univ _⟩
  have heq : (I.held X).image Prod.fst = univ.erase e.1 := by
    apply eq_of_subset_of_card_le hs
    rw [card_image_of_injOn (fun _ ha _ hb hp => hx.held_row ha hb hp),
      card_erase_of_mem (mem_univ _)]
    simpa using hsize
  have hrow : f.1 = e.1 := by
    by_contra hn
    have hm : f.1 ∈ (I.held X).image Prod.fst := by
      rw [heq]
      exact mem_erase.mpr ⟨hn,mem_univ _⟩
    obtain ⟨a,ha,haf⟩ := mem_image.mp hm
    exact ((hx.ready_iff hnf).mp hf).2 a ha haf
  rcases lt_trichotomy (I.ask e) (I.ask f) with h | h | h
  · exact False.elim (hne (hf e ⟨hrow.symm,h⟩).1)
  · exact I.ask_inj hrow.symm h
  · exact False.elim (hnf (he f ⟨hrow,h⟩).1)

private theorem nextProposal (hy : I.Reach Y) (hne : ¬ Y ⊆ X) :
    ∃ e ∈ Y, e ∉ X ∧ I.Ready X e := by
  induction hy with
  | start => exact False.elim (hne (empty_subset _))
  | @step Y e hy fresh can ih =>
    by_cases h : Y ⊆ X
    · exact ⟨e,mem_insert_self _ _, fun he => hne (insert_subset he h),can.mono h⟩
    · obtain ⟨a,ha,han,hcan⟩ := ih h
      exact ⟨a,mem_insert_of_mem ha,han,hcan⟩

private theorem chain (hd : (I.first.image Prod.snd).card = n-1)
    (hx : I.Reach X) (hy : I.Reach Y) (sx : I.first ⊆ X) (sy : I.first ⊆ Y) :
    X ⊆ Y ∨ Y ⊆ X := by
  let G := (X ∩ Y).powerset.filter I.Reach
  have h0 : I.first ∈ G :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_inter sx sy), first_reach (Subset.refl _)⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image G card ⟨_,h0⟩
  obtain ⟨hzi,hzr⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hzi
  have sf : I.first ⊆ Z := by
    have h : I.first ∪ Z ∈ G := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (subset_inter sx sy) hsub),(first_reach (Subset.refl _)).union hzr⟩
    have heq : Z = I.first ∪ Z := eq_of_subset_of_card_le subset_union_right (hmax _ h)
    exact heq.symm ▸ (subset_union_left : I.first ⊆ I.first ∪ Z)
  by_cases hxz : X ⊆ Z
  · exact .inl (hxz.trans (hsub.trans inter_subset_right))
  by_cases hyz : Y ⊆ Z
  · exact .inr (hyz.trans (hsub.trans inter_subset_left))
  obtain ⟨e,he,hne,hce⟩ := nextProposal hx hxz
  obtain ⟨f,hf,hnf,hcf⟩ := nextProposal hy hyz
  have heq := unique_enabled hd hzr sf hne hce hnf hcf
  subst f
  have hnew : insert e Z ∈ G := mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_inter.mpr ⟨he,hf⟩) hsub),hzr.step hne hce⟩
  have := hmax _ hnew
  rw [card_insert_of_not_mem hne] at this
  omega

theorem same_late (hd : (I.first.image Prod.snd).card = n-1)
    (hx : I.Reach X) (hy : I.Reach Y)
    (hc : (X \ I.first).card = (Y \ I.first).card) : X \ I.first = Y \ I.first := by
  have h1 := first_reach (I := I) (Subset.refl _)
  have heq : (X ∪ I.first).card = (Y ∪ I.first).card := by
    rw [← card_sdiff_add_card, ← card_sdiff_add_card Y, hc]
  have hxy : X ∪ I.first = Y ∪ I.first := by
    rcases chain hd (hx.union h1) (hy.union h1) subset_union_right subset_union_right with h | h
    · exact eq_of_subset_of_card_le h heq.ge
    · exact (eq_of_subset_of_card_le h heq.le).symm
  ext e
  have hh : e ∈ X ∪ I.first ↔ e ∈ Y ∪ I.first := by rw [hxy]
  simp only [mem_sdiff,mem_union] at hh ⊢
  tauto

private def upto (I : Market n) (k : ℕ) :=
  I.states.filter (fun X => (X \ I.first).card ≤ k)

private theorem level_mem {k : ℕ} :
    X ∈ upto I (k+1) \ upto I k ↔ I.Reach X ∧ (X \ I.first).card = k+1 := by
  have ha : X ∈ I.states ↔ I.Reach X := by simp [states]
  simp only [mem_sdiff,upto,mem_filter,ha]
  constructor
  · rintro ⟨⟨hx,h⟩,hne⟩
    exact ⟨hx,by have hn : ¬ (X \ I.first).card ≤ k := fun he => hne ⟨hx,he⟩; omega⟩
  · rintro ⟨hx,he⟩
    exact ⟨⟨hx,he.le⟩,fun h => by omega⟩

private theorem level_limit (hd : (I.first.image Prod.snd).card = n-1)
    (hs : I.Sparse T) (ht : I.Terminal T) (k : ℕ) :
    (upto I (k+1) \ upto I k).card ≤ 2^(n-(k+2)) := by
  let L := upto I (k+1) \ upto I k
  by_cases hn : L.Nonempty
  · obtain ⟨Y, hy, hmin⟩ := exists_min_image L card hn
    obtain ⟨hyr,hyk⟩ := level_mem.mp hy
    have hsub : ∀ X ∈ L, Y ⊆ X ∧ X \ Y ⊆ I.first \ Y := by
      intro X hx
      obtain ⟨hxr,hxk⟩ := level_mem.mp hx
      have he := same_late hd hyr hxr (hyk.trans hxk.symm)
      have hdif : (Y ∩ X) \ I.first = Y \ I.first := by
        ext e
        have hmem : e ∈ Y \ I.first ↔ e ∈ X \ I.first := by rw [he]
        simp only [mem_sdiff,mem_inter] at hmem ⊢
        tauto
      have hi : Y ∩ X ∈ L := level_mem.mpr ⟨hs.inter ht hyr hxr, by rw [hdif,hyk]⟩
      have hi' : Y ∩ X = Y := eq_of_subset_of_card_le inter_subset_left (hmin _ hi)
      refine ⟨?_,?_⟩
      · exact fun a ha => (mem_inter.mp (show a ∈ Y ∩ X from hi'.symm ▸ ha)).2
      · intro a ha
        obtain ⟨hax,hnay⟩ := mem_sdiff.mp ha
        refine mem_sdiff.mpr ⟨?_,hnay⟩
        by_contra hna
        have hxy : a ∈ Y \ I.first := by rw [he]; exact mem_sdiff.mpr ⟨hax,hna⟩
        exact hnay (mem_sdiff.mp hxy).1
    have hc : L.card ≤ (I.first \ Y).powerset.card := by
      apply card_le_card_of_injOn (fun X => X \ Y)
      · exact fun X hx => mem_powerset.mpr (hsub X hx).2
      · intro X hx Z hz hEq
        have hu : ∀ X ∈ L, (X \ Y) ∪ Y = X := by
          intro X hx
          ext a
          have hmem : a ∈ Y → a ∈ X := fun ha => (hsub X hx).1 ha
          simp only [mem_union,mem_sdiff]
          tauto
        exact (hu X hx).symm.trans ((congrArg (fun A => A ∪ Y) hEq).trans (hu Z hz))
    have hh := hs.support ht hyr (by omega)
    have hsplit := split_count I.first Y
    rw [inter_comm, first_card] at hsplit
    rw [card_powerset] at hc
    exact le_trans hc (Nat.pow_le_pow_right (by decide) (by omega))
  · have hz := not_nonempty_iff_eq_empty.mp hn
    change L.card ≤ _
    simp [hz]

theorem Sparse.optimal (hs : I.Sparse T) (hd : (I.first.image Prod.snd).card = n-1)
    (ht : I.Terminal T) : I.states.card = bound n (T.card-n) := by
  have aux : ∀ k, (upto I k).card ≤ bound n k := by
    intro k
    induction k with
    | zero =>
      have hsub : upto I 0 ⊆ I.first.powerset := by
        intro X hx
        have := (mem_filter.mp hx).2
        apply mem_powerset.mpr
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero this))
      have hc := card_le_card hsub
      rwa [card_powerset,first_card] at hc
    | succ k ih =>
      have hc := level_limit hd hs ht k
      have hu := card_sdiff_add_card (upto I (k+1)) (upto I k)
      have hs' : (upto I (k+1)).card ≤ (upto I (k+1) ∪ upto I k).card :=
        card_le_card subset_union_left
      rw [bound]
      omega
  apply le_antisymm _ ht.state_lower
  have hsub : I.states ⊆ upto I (T.card-n) := by
    intro X hx
    have hxt := ht.contains (mem_filter.mp hx).2
    have hs' := card_le_card (sdiff_subset_sdiff hxt (Subset.refl I.first))
    rw [card_sdiff ht.first_subset,first_card] at hs'
    exact mem_filter.mpr ⟨hx,hs'⟩
  exact le_trans (card_le_card hsub) (aux _)

end StableMatching.Market
