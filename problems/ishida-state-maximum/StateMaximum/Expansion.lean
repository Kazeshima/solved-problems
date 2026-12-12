import StateMaximum.Gaps

/-!
One step of the expansion. Every gap meeting A has a strongest
member of A. Select a stronger rival for each such member. Every
old row loses, and each new row lies immediately above its strongest
old row when one restricts the level lists to H and the enlarged set.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Level
variable {α : Type} [DecidableEq α] (L : Level α)
  (H A U : Finset α) {p q : α}

/-- q lies immediately above p in the list restricted to D. -/
def Next (D : Finset α) (p q : α) : Prop :=
  L.above p q ∧ ∀ z ∈ D, L.above p z → L.above z q → False

structure Expansion (B : Finset α) : Prop where
  sub : A ⊆ B
  off : Disjoint B H
  grow : B.card ≤ A.card * 2
  beats : ∀ p ∈ A, ∃ q ∈ B, L.above p q
  close : ∀ q ∈ B \ A, ∃ p ∈ A, L.Next (H ∪ B) p q

def heads := A.filter (fun p => ∀ q ∈ A, L.gap H q = L.gap H p → L.rank q ≤ L.rank p)

theorem heads_unique (hp : p ∈ L.heads H A) (hq : q ∈ L.heads H A)
    (he : L.gap H q = L.gap H p) : q = p := by
  obtain ⟨hm,h⟩ := mem_filter.mp hp
  obtain ⟨hn,g⟩ := mem_filter.mp hq
  exact L.inj (L.gap_target H he) (le_antisymm (h _ hn he) (g _ hm he.symm))

theorem heads_cover (hp : p ∈ A) :
    ∃ b ∈ L.heads H A, L.gap H p = L.gap H b ∧ L.rank p ≤ L.rank b := by
  let F := A.filter (fun q => L.gap H q = L.gap H p)
  have hm : p ∈ F := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image F L.rank ⟨p,hm⟩
  obtain ⟨ha,he⟩ := mem_filter.mp hb
  refine ⟨b,mem_filter.mpr ⟨ha,?_⟩,he.symm,hmax p hm⟩
  exact fun q hq h => hmax q (mem_filter.mpr ⟨hq,h.trans he⟩)

private abbrev Choices := ∀ b : {x // x ∈ L.heads H A}, {q // q ∈ L.rivals H U b.val}

private def added (f : L.Choices H A U) :=
  univ.image (fun b => (f b).val)

private theorem fresh (f : L.Choices H A U) : Disjoint A (L.added H A U f) := by
  apply disjoint_left.mpr
  intro q hq hm
  obtain ⟨b,_,rfl⟩ := mem_image.mp hm
  obtain ⟨_,hg,hl⟩ := mem_filter.mp (f b).property
  exact (not_lt_of_ge ((mem_filter.mp b.property).2 _ hq hg)) hl

private theorem added_inj (f : L.Choices H A U) :
    Function.Injective (fun b => (f b).val) := by
  intro b c h
  have hb := (mem_filter.mp (f b).property).2.1
  have hc := (mem_filter.mp (f c).property).2.1
  change (f b).val = (f c).val at h
  rw [h] at hb
  exact Subtype.ext (L.heads_unique H A c.property b.property (hb.symm.trans hc))

private theorem added_unique (f g : L.Choices H A U)
    (he : A ∪ L.added H A U f = A ∪ L.added H A U g) : f = g := by
  funext b
  have hm : (f b).val ∈ A ∪ L.added H A U g := by
    rw [← he]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ b))
  have hg := (mem_union.mp hm).resolve_left (fun h => disjoint_left.mp
    (L.fresh H A U f) h (mem_image_of_mem _ (mem_univ b)))
  obtain ⟨c,_,hc⟩ := mem_image.mp hg
  have heq := (mem_filter.mp (g c).property).2.1
  rw [hc] at heq
  have hcb : c = b := Subtype.ext (L.heads_unique H A b.property c.property
    (heq.symm.trans (mem_filter.mp (f b).property).2.1))
  subst c
  exact Subtype.ext hc.symm

private theorem adds_valid (ha : A ⊆ U) (hu : Disjoint U H)
    (f : L.Choices H A U) :
    L.Expansion H A (A ∪ L.added H A U f) ∧
    A ∪ L.added H A U f ⊆ U ∧
    (A ∪ L.added H A U f).card = A.card + (L.heads H A).card := by
  have hsub : A ∪ L.added H A U f ⊆ U := by
    refine union_subset ha ?_
    intro q hq
    obtain ⟨b,_,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp (f b).property).1
  have hc : (A ∪ L.added H A U f).card = A.card + (L.heads H A).card := by
    rw [card_union_of_disjoint (L.fresh H A U f),added,
      card_image_of_injective _ (L.added_inj H A U f),card_univ,Fintype.card_coe]
  refine ⟨⟨subset_union_left,Disjoint.mono_left hsub hu,?_,?_,?_⟩,hsub,hc⟩
  · have := card_le_card (show L.heads H A ⊆ A from filter_subset _ _)
    omega
  · intro p hp
    obtain ⟨b,hb,hg,hl⟩ := L.heads_cover H A hp
    let x : {x // x ∈ L.heads H A} := ⟨b,hb⟩
    obtain ⟨_,he,ht⟩ := mem_filter.mp (f x).property
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
      L.gap_target H (he.trans hg.symm),hl.trans_lt ht⟩
  · intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    obtain ⟨b,_,rfl⟩ := mem_image.mp ((mem_union.mp hm).resolve_left hn)
    obtain ⟨_,hg,ht⟩ := mem_filter.mp (f b).property
    refine ⟨b.val,(mem_filter.mp b.property).1,⟨L.gap_target H hg,ht⟩,?_⟩
    intro z hz hb hq
    rcases mem_union.mp hz with h | h
    · exact L.no_barrier H hg hb hq h
    have hg' : L.gap H z = L.gap H b.val := by
      have hsub : L.barriers H z ⊆ L.barriers H b.val := by
        intro a ha'
        obtain ⟨hm',ht',hl'⟩ := mem_filter.mp ha'
        exact mem_filter.mpr ⟨hm',ht'.trans hb.1,hb.2.trans hl'⟩
      have hs : L.barriers H (f b).val ⊆ L.barriers H z := by
        intro a ha'
        obtain ⟨hm',ht',hl'⟩ := mem_filter.mp ha'
        exact mem_filter.mpr ⟨hm',ht'.trans hq.1,hq.2.trans hl'⟩
      have he : (L.barriers H (f b).val).card = (L.barriers H b.val).card :=
        congrArg (fun x : Σ _ : α, ℕ => x.2) hg
      exact Sigma.ext hb.1 (heq_of_eq (le_antisymm (card_le_card hsub)
        (he.ge.trans (card_le_card hs))))
    rcases mem_union.mp h with hm' | hm'
    · exact (not_lt_of_ge ((mem_filter.mp b.property).2 z hm' hg')) hb.2
    · obtain ⟨c,_,rfl⟩ := mem_image.mp hm'
      have hcb : c = b := Subtype.ext (L.heads_unique H A b.property c.property
        ((mem_filter.mp (f c).property).2.1.symm.trans hg'))
      subst c
      exact lt_irrefl _ hq.2

theorem expansion_count {m : ℕ} (ha : A ⊆ L.prune H U m) (hu : Disjoint U H) :
    ∃ d ≤ A.card, m^d ≤ (U.powerset.filter (fun B =>
        L.Expansion H A B ∧ B.card = A.card + d)).card := by
  refine ⟨(L.heads H A).card,card_le_card (filter_subset _ _),?_⟩
  have hc : m^(L.heads H A).card ≤ (univ : Finset (L.Choices H A U)).card := by
    rw [card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
    calc
      _ = ∏ _b : {x // x ∈ L.heads H A}, m := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun b _ => (mem_filter.mp (ha (mem_filter.mp b.property).1)).2)
  refine le_trans hc ?_
  apply card_le_card_of_injOn (fun f => A ∪ L.added H A U f)
  · intro f _
    obtain ⟨he,hs,hc'⟩ := L.adds_valid H A U (ha.trans (filter_subset _ _)) hu f
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,he,hc'⟩
  · exact fun f _ g _ he => L.added_unique H A U f g he

end StateMaximum.Level
