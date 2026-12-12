import StableMatching.Sparse
import StableMatching.Support

/-!
Tools for counting histories by the number of proposals beyond the
senders' first proposals. Any deficit of occupied receivers compared
with the number of senders already seen enables a later offer.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n k : ℕ} {I : Market n} {T X Y : History n} {e : Event n}

theorem later_step (hn : e ∉ X) (he : e ∉ I.first) :
    (insert e X \ I.first).card = (X \ I.first).card+1 := by
  have heq : insert e X \ I.first = insert e (X \ I.first) := by
    ext a
    by_cases h : a = e
    · simp [h,he]
    · simp [h]
  rw [heq, card_insert_of_not_mem (by simp [hn])]

theorem initial_step (he : e ∈ I.first) :
    insert e X \ I.first = X \ I.first := by
  ext a
  by_cases h : a = e
  · simp [h,he]
  · simp [h]

theorem Reach.before_later (hy : I.Reach Y) (hk : k < (Y \ I.first).card) :
    ∃ (X : History n) (e : Event n), I.Reach X ∧ X ⊆ Y ∧
      (X \ I.first).card = k ∧ e ∉ X ∧ I.Ready X e ∧ e ∉ I.first := by
  induction hy with
  | start => simp at hk
  | @step Y e hy fresh can ih =>
    by_cases h : k < (Y \ I.first).card
    · obtain ⟨X,a,hx,sub,hc,rest⟩ := ih h
      exact ⟨X,a,hx,sub.trans (subset_insert _ _),hc,rest⟩
    by_cases he : e ∈ I.first
    · rw [initial_step he] at hk
      contradiction
    rw [later_step fresh he] at hk
    exact ⟨Y,e,hy,subset_insert _ _,by omega,fresh,can,he⟩

theorem Reach.truncate (hy : I.Reach Y) (hk : k ≤ (Y \ I.first).card) :
    ∃ X, I.Reach X ∧ X ⊆ Y ∧ (X \ I.first).card = k := by
  rcases hk.eq_or_lt with h | h
  · exact ⟨Y,hy,Subset.refl _,h.symm⟩
  obtain ⟨X,_,hx,sub,hc,_⟩ := hy.before_later h
  exact ⟨X,hx,sub,hc⟩

theorem Reach.free_extend (hx : I.Reach X)
    (ht : (X.image Prod.snd).card < (X ∩ I.first).card) :
    ∃ e, e ∉ X ∧ I.Ready X e ∧ e ∉ I.first := by
  have hn : ¬ X.image Prod.fst ⊆ (I.held X).image Prod.fst := by
    intro hs
    have hc := (card_le_card hs).trans card_image_le
    rw [held_size,hx.rows] at hc
    omega
  obtain ⟨p,hp,hfree⟩ := not_subset.mp hn
  obtain ⟨f,hf,hfp⟩ := mem_image.mp hp
  have hfree' : ¬ ∃ g ∈ I.held X, g.1 = p := fun h => hfree (mem_image.mpr h)
  let S := (univ : History n).filter (fun a => a.1 = p ∧ a ∉ X)
  have hs : S.Nonempty := by
    by_contra h
    apply hfree'
    refine hx.rows_if_covered ?_ p
    intro r
    refine ⟨(p,r), ?_, rfl⟩
    by_contra ha
    exact h ⟨(p,r),mem_filter.mpr ⟨mem_univ _,rfl,ha⟩⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image S I.ask hs
  obtain ⟨hep,hen⟩ := (mem_filter.mp he).2
  refine ⟨e,hen,(hx.ready_iff hen).mpr ⟨?_,?_⟩,?_⟩
  · intro a ha
    by_contra hna
    exact (not_lt_of_ge (hmin a (mem_filter.mpr
      ⟨mem_univ _,ha.1.trans hep,hna⟩))) ha.2
  · exact fun g hg hge => hfree' ⟨g,hg,hge.trans hep⟩
  · intro h
    have hne : e ≠ f := by rintro rfl; contradiction
    exact hen (hx.previous hf e (first_earlier h (hep.trans hfp.symm) hne)).1

theorem Reach.free_of_later (hx : I.Reach X)
    (fresh : e ∉ X) (can : I.Ready X e) (he : e ∉ I.first) :
    (X.image Prod.snd).card < (X ∩ I.first).card := by
  obtain ⟨f,hf⟩ := not_not.mp (mt mem_first.mpr he)
  have hm : e.1 ∈ X.image Prod.fst := mem_image.mpr ⟨f,(can f hf).1,hf.1⟩
  have hs := hx.card_free fresh can
  have hpos : 0 < (X.image Prod.fst).card := card_pos.mpr ⟨_,hm⟩
  rw [card_erase_of_mem hm,hx.rows] at hs
  rw [hx.rows] at hpos
  omega

end StableMatching.Market
