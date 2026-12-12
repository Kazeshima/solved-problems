import StableMatching.Prefixes
import StableMatching.Rigid

/-!
For n−1 distinct first choices, one first offer f loses and the other
n−1 initial offers have pairwise different destinations. Before another
noninitial offer can be made, the first offers already made must include
f and the initial winner at every previously used noninitial destination,
as well as the initial winner against f. This criterion is sufficient too.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n k : ℕ} (I : Market n) (f : Event n) (X : History n)

structure Collision : Prop where
  distinct : (I.first.image Prod.snd).card = n-1
  loser : f ∈ I.first \ I.held I.first

def seen : Finset (Agent n) := insert f.2 ((X \ I.first).image Prod.snd)

def required : History n := insert f ((I.held I.first).filter (fun a => a.2 ∈ I.seen f X))

variable {I f X} {Y T B : History n} {a : Event n}

theorem collision_exists (hn : 0 < n) (hd : (I.first.image Prod.snd).card = n-1) :
    ∃ f, I.Collision f := by
  have hc : 0 < (I.first \ I.held I.first).card := by
    rw [card_sdiff held_subset,held_size,first_card,hd]
    omega
  obtain ⟨f,hf⟩ := card_pos.mp hc
  exact ⟨f,hd,hf⟩

namespace Collision
variable (hc : I.Collision f)
include hc

theorem initial : f ∈ I.first := (mem_sdiff.mp hc.loser).1

theorem only (ha : a ∈ I.first) (hne : a ≠ f) : a ∈ I.held I.first := by
  by_contra hn
  have h2 := one_lt_card.mpr
    ⟨a,show a ∈ I.first \ I.held I.first from mem_sdiff.mpr ⟨ha,hn⟩,f,hc.loser,hne⟩
  rw [card_sdiff held_subset,held_size,hc.distinct,first_card] at h2
  omega

theorem required_sub : I.required f X ⊆ I.first :=
  insert_subset hc.initial ((filter_subset _ _).trans held_subset)

theorem required_card (hcov : I.seen f X ⊆ I.first.image Prod.snd) :
    (I.required f X).card = (I.seen f X).card + 1 := by
  let W := (I.held I.first).filter (fun a => a.2 ∈ I.seen f X)
  have heq : W.image Prod.snd = I.seen f X := by
    ext r
    constructor
    · intro hr
      obtain ⟨e,he,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp he).2
    · intro hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hcov hr)
      obtain ⟨e,he,heq⟩ := I.best_at ha
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heq.symm ▸ hr⟩,heq⟩
  have hi : Set.InjOn Prod.snd (↑W : Set (Event n)) :=
    fun _ ha _ hb h => held_col (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  have hn : f ∉ W := fun hf => (mem_sdiff.mp hc.loser).2 (mem_filter.mp hf).1
  change (insert f W).card = _
  rw [card_insert_of_not_mem hn, ←heq, card_image_of_injOn hi]

/-- At any prefix with one more sender than occupied receivers, all
occupied receivers are already covered by initial winners. -/
theorem mandatory (ht : (X.image Prod.snd).card < (X ∩ I.first).card) :
    I.seen f X ⊆ I.first.image Prod.snd ∧ I.required f X ⊆ X := by
  let B := X ∩ I.first
  let A := B.erase f
  have ha : A ⊆ I.held I.first := by
    intro e he
    obtain ⟨hne,hb⟩ := mem_erase.mp he
    exact hc.only (mem_inter.mp hb).2 hne
  have hab : A ⊆ B := erase_subset _ _
  have hax : A ⊆ X := hab.trans inter_subset_left
  have heq : (A.image Prod.snd).card = A.card :=
    card_image_of_injOn (fun a ha' b hb' he => held_col (ha ha') (ha hb') he)
  have hle : (A.image Prod.snd).card ≤ (X.image Prod.snd).card :=
    card_le_card (image_subset_image hax)
  change (X.image Prod.snd).card < B.card at ht
  have hfb : f ∈ B := by
    by_contra h
    have hh : A = B := erase_eq_of_not_mem h
    rw [hh] at heq hle
    omega
  have hsize : A.card = B.card-1 := card_erase_of_mem hfb
  have himg : A.image Prod.snd = X.image Prod.snd :=
    eq_of_subset_of_card_le (image_subset_image hax) (by omega)
  have hs : I.seen f X ⊆ A.image Prod.snd := by
    rw [himg]
    exact insert_subset (mem_image_of_mem _ (mem_inter.mp hfb).1) (image_subset_image sdiff_subset)
  refine ⟨hs.trans (image_subset_image (hab.trans inter_subset_right)),
    insert_subset (mem_inter.mp hfb).1 ?_⟩
  intro e he
  obtain ⟨hew,hes⟩ := mem_filter.mp he
  obtain ⟨g,hg,hge⟩ := mem_image.mp (hs hes)
  exact held_col (ha hg) hew hge ▸ hax hg

theorem sufficient (hcov : I.seen f X ⊆ I.first.image Prod.snd)
    (hsub : I.required f X ⊆ Y) (hle : Y \ I.first ⊆ X \ I.first) :
    (Y.image Prod.snd).card < (Y ∩ I.first).card := by
  let B := Y ∩ I.first
  have hfb : f ∈ B :=
    mem_inter.mpr ⟨hsub (mem_insert_self _ _),hc.initial⟩
  have cover : I.seen f X ⊆ (B.erase f).image Prod.snd := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hcov hr)
    obtain ⟨e,he,heq⟩ := I.best_at ha
    have hen : e ≠ f := fun he' => (mem_sdiff.mp hc.loser).2 (he' ▸ he)
    have hey : e ∈ Y := hsub (mem_insert_of_mem
      (mem_filter.mpr ⟨he,heq.symm ▸ hr⟩))
    exact mem_image.mpr ⟨e,mem_erase.mpr ⟨hen,mem_inter.mpr ⟨hey,held_subset he⟩⟩,heq⟩
  have hall : Y.image Prod.snd ⊆ (B.erase f).image Prod.snd := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    by_cases h : e = f
    · subst e
      exact cover (mem_insert_self _ _)
    by_cases hfirst : e ∈ I.first
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_inter.mpr ⟨he,hfirst⟩⟩)
    exact cover (mem_insert_of_mem (mem_image_of_mem _ (hle (mem_sdiff.mpr ⟨he,hfirst⟩))))
  exact lt_of_le_of_lt ((card_le_card hall).trans card_image_le) (card_erase_lt_of_mem hfb)

theorem late_le (hx : I.Reach X) (hy : I.Reach Y)
    (hl : (Y \ I.first).card ≤ (X \ I.first).card) :
    Y \ I.first ⊆ X \ I.first := by
  obtain ⟨Z,hz,sub,hcard⟩ := hx.truncate hl
  rw [← same_late hc.distinct hz hy hcard]
  exact sdiff_subset_sdiff sub (Subset.refl _)

end Collision
end StableMatching.Market
