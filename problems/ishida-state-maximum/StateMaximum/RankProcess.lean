import StateMaximum.RankUpdate

/-!
Maintain at most one free row among the rows that have begun. Whenever
an empty receiver is reached, start an unused row unless all h rows are
now held. This produces the update rule in (27) up to completion or
the first request for a rank larger than h-b.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n b : ℕ} (I : Market n) {e f : Event n} {p q : Agent n} {X Y : History n}
  {W H : Finset (Agent n)}

structure Running (b : ℕ) (H W : Finset (Agent n)) (X : History n) (p : Agent n) : Prop where
  reach : (I.race b).Reach X
  rows : X.image Prod.fst ⊆ H
  touched : X.image Prod.snd ⊆ W
  designated : ∀ f ∈ X, b < I.position f
  current : p ∈ H
  free : p ∉ (I.race b).holders X
  single : X.image Prod.fst ⊆ insert p ((I.race b).holders X)

theorem running_start (b : ℕ) (W : Finset (Agent n)) (hp : p ∈ H) :
    I.Running b H W ∅ p := by
  refine ⟨.start,?_,?_,?_,hp,?_,?_⟩ <;> simp [holders,held]

variable {I}

private theorem holders_sub (J : Market n) (X : History n) :
    J.holders X ⊆ X.image Prod.fst := image_subset_image held_subset

theorem Running.next (hx : I.Running b H W X p) (hw : I.Initial W)
    (hc : H.card = W.card) (hb : b + pointers X p < W.card) :
    let e := (p,I.target (b + pointers X p) p)
    let Y := insert e X
    (I.race b).Reach Y ∧ Y.image Prod.fst ⊆ H ∧ Y.image Prod.snd ⊆ W ∧
    (∀ f ∈ Y, b < I.position f) ∧ I.grade b e = pointers X p + 1 ∧
    (Y.image Prod.snd = W ∨ ∃ q, I.Running b H W Y q ∧
      pointers Y q = min (I.grade b e) (I.load b X e.2)) := by
  let e := (p,I.target (b + pointers X p) p)
  let Y := insert e X
  have hn : b + pointers X p < n :=
    hb.trans_le (by simpa using card_le_univ W)
  obtain ⟨he,hready,hg⟩ := hx.reach.next_designated hx.free hn
  have hy : (I.race b).Reach Y := .step hx.reach he hready
  have hs : Y.image Prod.fst ⊆ H := by
    rw [show Y = insert e X from rfl,image_insert]
    exact insert_subset hx.current hx.rows
  have hpos : I.position e = b + pointers X p + 1 := I.target_position _ hn
  have hw' : Y.image Prod.snd ⊆ W := by
    rw [show Y = insert e X from rfl,image_insert]
    exact insert_subset (hw.position.mp (by omega)) hx.touched
  have hd : ∀ f ∈ Y, b < I.position f := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · omega
    · exact hx.designated _ hf
  refine ⟨hy,hs,hw',hd,hg,?_⟩
  have hcount : (Y.image Prod.fst).card ≤ (X.image Prod.snd).card + 1 := by
    have hsub : Y.image Prod.fst ⊆ insert p ((I.race b).holders X) := by
      rw [show Y = insert e X from rfl,image_insert]
      exact insert_subset (mem_insert_self _ _) hx.single
    have hu := card_le_card hsub
    rw [card_insert_of_not_mem hx.free,hx.reach.holders_card] at hu
    exact hu
  by_cases h : e.2 ∈ X.image Prod.snd
  · obtain ⟨f,hf,hfe⟩ := mem_image.mp h
    obtain ⟨g,hg,hgf⟩ := (I.race b).best_at hf
    have hge := hgf.trans hfe
    obtain ⟨q,hq,hnq,heq⟩ := hx.reach.collision_load he hready hg hge
      (hd _ (mem_insert_self _ _)) (hx.designated _ (held_subset hg))
    right
    refine ⟨q,⟨hy,hs,hw',hd,hs hq,hnq,?_⟩,heq⟩
    have herr : e.2 ∈ X.image Prod.snd := mem_image.mpr ⟨f,hf,hfe⟩
    refine (eq_of_subset_of_card_le (insert_subset (show q ∈ Y.image Prod.fst from hq)
      (holders_sub (I.race b) Y)) ?_).ge
    rw [card_insert_of_not_mem hnq,hy.holders_card,show Y = insert e X from rfl,
      image_insert Prod.snd,insert_eq_of_mem herr]
    exact hcount
  · have hs' : (I.race b).holders Y = Y.image Prod.fst := by
      apply eq_of_subset_of_card_le (holders_sub _ _)
      rw [hy.holders_card,show Y = insert e X from rfl,image_insert Prod.snd,
        card_insert_of_not_mem h]
      exact hcount
    by_cases hfull : Y.image Prod.snd = W
    · exact .inl hfull
    right
    have hu : H.card > (Y.image Prod.fst).card := by
      rw [hc,← hs',hy.holders_card]
      exact card_lt_card ⟨hw',fun hs => hfull (Subset.antisymm hw' hs)⟩
    have hnsub : ¬ H ⊆ Y.image Prod.fst := fun hsub => (not_le_of_gt hu) (card_le_card hsub)
    obtain ⟨q,hq,hnq⟩ := not_subset.mp hnsub
    have hp : pointers Y q = 0 := Nat.eq_zero_of_not_pos (mt pointers_pos.mp hnq)
    refine ⟨q,⟨hy,hs,hw',hd,hq,?_,?_⟩,?_⟩
    · rwa [hs']
    · rw [hs']
      exact subset_insert _ _
    · rw [hp,I.load_empty b h,Nat.min_zero]

end StableMatching.Market
