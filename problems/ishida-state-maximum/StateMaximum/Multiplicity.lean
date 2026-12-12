import StateMaximum.Residual

/-!
Prescribing fewer eligible suffix rows creates many more prefixes.
For V contained in U, lower the counter of each sender of U minus V
to any value strictly below d. The resulting prefix recovers both
the original prefix and all the selected counter values.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (W U V : Finset (Agent n))

def suffixClass :=
  (I.prefixes (fun _ => W.card)).filter (fun X => I.eligible W X = U)

private abbrev Counters := {p // p ∈ U \ V} → Fin W.card

private def vary (X : History n) (c : Counters W U V) (p : Agent n) :=
  if hp : p ∈ U \ V then (c ⟨p,hp⟩).val else pointers X p

private def replayed (X : History n) (c : Counters W U V) (Y : History n) : Prop :=
  Y ∈ I.suffixClass W V ∧ I.holders Y = I.holders X ∧
  ∀ p, p ∉ I.holders X → pointers Y p = vary W U V X c p

private theorem replay_to (sub : V ⊆ U) (X : History n) (c : Counters W U V) :
    ∃ Y, X ∈ I.suffixClass W U → I.replayed W U V X c Y := by
  by_cases hx : X ∈ I.suffixClass W U
  · obtain ⟨hr,he⟩ := mem_filter.mp hx
    have hu : ∀ p ∈ U, pointers X p = W.card ∧ p ∉ I.holders X := by
      intro p hp
      exact mem_eligible.mp (he.symm ▸ hp)
    have hc : ∀ p, p ∉ I.holders X → vary W U V X c p ≤ pointers X p := by
      intro p _
      unfold vary
      split
      · rename_i hp
        rw [(hu p (mem_sdiff.mp hp).1).1]
        exact (c ⟨p,hp⟩).isLt.le
      · exact le_rfl
    have h := I.mem_prefixes.mp hr
    obtain ⟨Y,hy,hs,hh,hyc⟩ := h.1.lower rfl hc
    have hv : I.PrefixRun (fun _ => W.card) Y :=
      ⟨hy,fun p => le_trans (pointers_mono hs p) (h.2 p)⟩
    refine ⟨Y,fun _ => ⟨mem_filter.mpr ⟨I.mem_prefixes.mpr hv,?_⟩,hh,hyc⟩⟩
    ext p
    rw [mem_eligible,hh]
    constructor
    · rintro ⟨hY,hf⟩
      by_contra hn
      have hX : pointers X p = W.card :=
        le_antisymm (h.2 p) (le_trans hY.ge (pointers_mono hs p))
      have hp : p ∈ U := he ▸ mem_eligible.mpr ⟨hX,hf⟩
      have hd := mem_sdiff.mpr ⟨hp,hn⟩
      rw [hyc p hf,vary,dif_pos hd] at hY
      exact (c ⟨p,hd⟩).isLt.ne hY
    · intro hp
      obtain ⟨hX,hf⟩ := hu p (sub hp)
      have hd : p ∉ U \ V := fun h' => (mem_sdiff.mp h').2 hp
      exact ⟨by rw [hyc p hf,vary,dif_neg hd,hX],hf⟩
  · exact ⟨∅,fun h => False.elim (hx h)⟩

theorem suffix_multiplicity (sub : V ⊆ U) :
    (I.suffixClass W U).card * W.card^(U \ V).card ≤ (I.suffixClass W V).card := by
  let T := (I.suffixClass W U) ×ˢ (univ : Finset (Counters W U V))
  have hs : T.card = (I.suffixClass W U).card * W.card^(U \ V).card := by
    simp only [T,Counters,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have h : ∀ a : History n × Counters W U V, ∃ Y, a.1 ∈ I.suffixClass W U →
      I.replayed W U V a.1 a.2 Y := fun a => I.replay_to W U V sub a.1 a.2
  choose f hf using h
  rw [← hs]
  apply card_le_card_of_injOn f
  · exact fun a ha => (hf a (mem_product.mp ha).1).1
  intro a ha b hb heq
  have ha' := (mem_product.mp ha).1
  have hb' := (mem_product.mp hb).1
  obtain ⟨hxa,hua⟩ := mem_filter.mp ha'
  obtain ⟨hxb,hub⟩ := mem_filter.mp hb'
  obtain ⟨_,hha,hca⟩ := hf a ha'
  obtain ⟨_,hhb,hcb⟩ := hf b hb'
  rw [heq] at hha hca
  have hh := hhb.symm.trans hha
  have hptr : ∀ p, p ∉ I.holders a.1 →
      vary W U V a.1 a.2 p = vary W U V b.1 b.2 p :=
    fun p hp => (hca p hp).symm.trans (hcb p (by rwa [hh]))
  apply Prod.ext
  · apply (I.mem_prefixes.mp hxa).1.grid_inj (I.mem_prefixes.mp hxb).1 rfl hh
    intro p hp
    by_cases hd : p ∈ U \ V
    · have hU := (mem_sdiff.mp hd).1
      exact (mem_eligible.mp (hua.symm ▸ hU)).1.trans (mem_eligible.mp (hub.symm ▸ hU)).1.symm
    · simpa only [vary,dif_neg hd] using hptr p hp
  · funext p
    have hu : p.val ∈ I.eligible W a.1 := by rw [hua]; exact (mem_sdiff.mp p.property).1
    have hp : p.val ∉ I.holders a.1 := (mem_eligible.mp hu).2
    exact Fin.ext (by simpa only [vary,dif_pos p.property] using hptr p.val hp)

end StableMatching.Market
