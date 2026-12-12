import StableMatching.Prime

/-!
When an indecomposable market has n−1 different first choices and only
2n−1 proposals in total, every receiver has at most one losing proposal.
This makes rejection witnesses unique and forces intersection closure.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {X Y T : History n} {e f : Event n}

theorem first_earlier (he : e ∈ I.first) (h : e.1 = f.1) (hne : e ≠ f) :
    I.Earlier e f := by
  refine ⟨h,?_⟩
  rcases lt_trichotomy (I.ask e) (I.ask f) with hl | heq | hl
  · exact hl
  · exact False.elim (hne (I.ask_inj h heq))
  · exact False.elim (mem_first.mp he ⟨f,h.symm,hl⟩)

theorem Reach.rows (h : I.Reach X) :
    (X.image Prod.fst).card = (X ∩ I.first).card := by
  have heq : X.image Prod.fst = (X ∩ I.first).image Prod.fst := by
    apply Subset.antisymm _ (image_subset_image inter_subset_left)
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,hp⟩ := I.first_one e.1
    have hfx : f ∈ X := by
      by_cases hn : f = e
      · exact hn.symm ▸ he
      · exact (h.previous he f (first_earlier hf hp hn)).1
    exact mem_image.mpr ⟨f,mem_inter.mpr ⟨hfx,hf⟩,hp⟩
  rw [heq]
  exact card_image_of_injOn (fun _ ha _ hb hp =>
    first_unique (mem_inter.mp ha).2 (mem_inter.mp hb).2 hp)

theorem held_size (I : Market n) (X : History n) :
    (I.held X).card = (X.image Prod.snd).card := by
  have heq : X.image Prod.snd = (I.held X).image Prod.snd := by
    apply Subset.antisymm _ (image_subset_image held_subset)
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr (I.best_at he)
  rw [heq]
  exact (card_image_of_injOn (fun _ ha _ hb hr => held_col ha hb hr)).symm

theorem Reach.card_free (hx : I.Reach X) (hn : e ∉ X) (can : I.Ready X e) :
    (X.image Prod.snd).card ≤ ((X.image Prod.fst).erase e.1).card := by
  have hsub : (I.held X).image Prod.fst ⊆ (X.image Prod.fst).erase e.1 := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_erase.mpr ⟨((hx.ready_iff hn).mp can).2 a ha,
      mem_image_of_mem _ (held_subset ha)⟩
  have := card_le_card hsub
  rwa [card_image_of_injOn (fun _ ha _ hb hp => hx.held_row ha hb hp), held_size] at this

/-- An initial offer in a prime market of size at least two must be
contested at some time. Otherwise the sender would be an isolated vertex. -/
theorem Terminal.contested (h : I.Terminal T) (hp : I.Prime) (hn : 2 ≤ n)
    (he : e ∈ I.first) : ∃ f ∈ T \ I.held T, f.2 = e.2 := by
  have het := h.first_subset he
  by_contra hnone
  have heh : e ∈ I.held T := by
    by_contra hno
    exact hnone ⟨e,mem_sdiff.mpr ⟨het,hno⟩,rfl⟩
  have hproper : ({e.1} : Finset (Agent n)) ≠ univ := by
    intro hfull
    have := congrArg card hfull
    simp at this
    omega
  apply h.prime_iff.mp hp {e.1} (singleton_nonempty _) hproper
  intro a ha b hb heq hpa
  have hrow := mem_singleton.mp hpa
  have hea : e = a := by
    by_contra hne
    exact (mem_held.mp heh).2
      (h.reach.previous ha e (first_earlier he hrow.symm hne)).2
  subst a
  have hbh : b ∈ I.held T := by
    by_contra hno
    exact hnone ⟨b,mem_sdiff.mpr ⟨hb,hno⟩,heq.symm⟩
  exact mem_singleton.mpr (congrArg Prod.fst (held_col hbh heh heq.symm))

def Sparse (I : Market n) (T : History n) : Prop :=
  Set.InjOn Prod.snd (↑(T \ I.held T) : Set (Event n))

theorem Terminal.sparse (h : I.Terminal T) (hp : I.Prime) (hn : 2 ≤ n)
    (hq : T.card = 2*n-1) (hd : (I.first.image Prod.snd).card = n-1) : I.Sparse T := by
  have hsub : I.first.image Prod.snd ⊆ (T \ I.held T).image Prod.snd := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr (h.contested hp hn he)
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  have := card_le_card hsub
  rw [hd] at this
  rw [card_sdiff held_subset, h.held_card, hq]
  omega

theorem Sparse.small (hs : I.Sparse T) (hx : X ⊆ T) :
    X.card ≤ 2*(X.image Prod.snd).card := by
  have b1 : (X \ I.held T).card ≤ (X.image Prod.snd).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ ha => mem_image_of_mem _ (mem_sdiff.mp ha).1
    · intro a ha b hb hab
      exact hs (mem_sdiff.mpr ⟨hx (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩)
        (mem_sdiff.mpr ⟨hx (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2⟩) hab
  have b2 : (X ∩ I.held T).card ≤ (X.image Prod.snd).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ ha => mem_image_of_mem _ (mem_inter.mp ha).1
    · exact fun _ ha _ hb he => held_col (mem_inter.mp ha).2 (mem_inter.mp hb).2 he
  have hsub : X ⊆ (X \ I.held T) ∪ (X ∩ I.held T) := by
    intro a ha
    by_cases hn : a ∈ I.held T
    · exact mem_union_right _ (mem_inter.mpr ⟨ha,hn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hn⟩)
  have := le_trans (card_le_card hsub) (card_union_le _ _)
  omega

private theorem Sparse.blocker (hs : I.Sparse T) (he : e ∈ T) (hf : f ∈ T)
    (hb : I.Beats f e) : f ∈ I.held T := by
  have hne : e ∉ I.held T := fun h => (mem_held.mp h).2 ⟨f,hf,hb⟩
  by_contra hn
  have hfe := hs (show f ∈ T \ I.held T from mem_sdiff.mpr ⟨hf,hn⟩)
    (show e ∈ T \ I.held T from mem_sdiff.mpr ⟨he,hne⟩) hb.1
  exact hb.2.ne (congrArg I.keep hfe.symm)

theorem Sparse.inter (hs : I.Sparse T) (ht : I.Terminal T)
    (hx : I.Reach X) (hy : I.Reach Y) : I.Reach (X ∩ Y) := by
  induction hx with
  | start => rw [empty_inter]; exact .start
  | @step X e hx fresh can ih =>
    by_cases he : e ∈ Y
    · have heq : insert e X ∩ Y = insert e (X ∩ Y) := by
        ext a
        by_cases h : a = e
        · simp [h, he]
        · simp [h]
      rw [heq]
      refine .step ih (by simp [fresh]) ?_
      intro f hf
      obtain ⟨hfx,g,hg,hgf⟩ := can f hf
      obtain ⟨hfy,a,ha,haf⟩ := hy.previous he f hf
      have hgh := hs.blocker (ht.contains hx hfx) (ht.contains hx hg) hgf
      have hah := hs.blocker (ht.contains hy hfy) (ht.contains hy ha) haf
      have hga := held_col hgh hah (hgf.1.trans haf.1.symm)
      exact ⟨mem_inter.mpr ⟨hfx,hfy⟩,g,mem_inter.mpr ⟨hg,hga.symm ▸ ha⟩,hgf⟩
    · have heq : insert e X ∩ Y = X ∩ Y := by
        ext a
        by_cases h : a = e
        · simp [h,he]
        · simp [h]
      rwa [heq]

theorem split_count (X Y : History n) : (X \ Y).card + (X ∩ Y).card = X.card := by
  have he : X \ Y = X \ (X ∩ Y) := by ext a; simp
  rw [he, card_sdiff_add_card_eq_card inter_subset_left]

/-- Every history containing k positive later proposals uses at least
k+1 senders. Just before the last later proposal, one sender is free. -/
theorem Sparse.support (hs : I.Sparse T) (ht : I.Terminal T) (hx : I.Reach X)
    (hp : 0 < (X \ I.first).card) : (X \ I.first).card + 1 ≤ (X ∩ I.first).card := by
  induction hx with
  | start => simp at hp
  | @step X e hx fresh can ih =>
    by_cases he : e ∈ I.first
    · have heq : insert e X \ I.first = X \ I.first := by
        ext a
        by_cases h : a = e <;> simp [h,he]
      rw [heq] at hp ⊢
      exact le_trans (ih hp) (card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _)))
    · have hn : ∃ f, I.Earlier f e := by
        by_contra hn
        exact he (mem_first.mpr hn)
      obtain ⟨f,hf⟩ := hn
      have hm : e.1 ∈ X.image Prod.fst := mem_image.mpr ⟨f,(can f hf).1,hf.1⟩
      have hc := hx.card_free fresh can
      rw [card_erase_of_mem hm, hx.rows] at hc
      have hne : 0 < (X ∩ I.first).card := by
        rw [← hx.rows]
        exact card_pos.mpr ⟨_,hm⟩
      have heq : insert e X ∩ I.first = X ∩ I.first := by
        ext a
        by_cases h : a = e <;> simp [h,he]
      have hnew := split_count (insert e X) I.first
      rw [card_insert_of_not_mem fresh,heq] at hnew
      rw [heq]
      have := hs.small (ht.contains hx)
      omega

end StableMatching.Market
