import MaximizerStructure.Frequency
import MaximizerStructure.Full

/-!
Select at most two nonfinal receivers giving a large reward in a
protected market. If everyone starts at one receiver, the other
one is chosen at the first possible step after the initial offers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {T : History n} {f : Event n}

theorem Protected.not_initial (h : I.Protected T) (ht : I.Terminal T)
    (hs : Sole T f) (hn : 2 ≤ n) (e : Event n) (he : e ∈ I.first) : e.2 ≠ f.2 := by
  intro heq
  obtain ⟨a,ha,hae⟩ := ht.contested (h.doublyPrime ht (by omega)).2 hn he
  obtain ⟨ha',hb⟩ := mem_sdiff.mp ha
  have he' := hs.2 _ ha' (hae.trans heq)
  exact hb (he'.symm ▸ hs.held I)

theorem Protected.duplicate (h : I.Protected T) (ht : I.Terminal T)
    (hs : Sole T f) (hn : 2 ≤ n) :
    ∃ a ∈ I.first, ∃ b ∈ I.first, a ≠ b ∧ a.2 = b.2 := by
  by_contra hb
  have hi : Set.InjOn Prod.snd (↑I.first : Set (Event n)) := by
    intro a ha b hb' he
    by_contra hne
    exact hb ⟨a,ha,b,hb',hne,he⟩
  have hu : I.first.image Prod.snd = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn hi]; simp)
  have hm : f.2 ∈ I.first.image Prod.snd := by rw [hu]; exact mem_univ _
  obtain ⟨e,he,heq⟩ := mem_image.mp hm
  exact h.not_initial ht hs hn e he heq

theorem Protected.second_visit (h : I.Protected T) (ht : I.Terminal T)
    (hs : Sole T f) (hn : 3 ≤ n) {e : Event n} (he : e ∈ I.first)
    (hc : ∀ a ∈ I.first, a.2 = e.2) :
    ∃ s ≠ e.2, s ≠ f.2 ∧ 2 ≤ (visits (visits I.states e.2) s).card := by
  have hfirst : I.Reach I.first := first_reach Subset.rfl
  have hi : I.first.image Prod.snd = {e.2} := by
    ext t
    rw [mem_singleton,mem_image]
    exact ⟨fun ⟨a,ha,heq⟩ => heq.symm.trans (hc a ha),fun h => ⟨e,he,h.symm⟩⟩
  have hp : ∃ p, p ∉ I.holders I.first := by
    by_contra! h
    have hu := eq_univ_of_forall h
    have hm := hfirst.holders_card
    rw [hu,hi,card_singleton,card_univ,Fintype.card_fin] at hm
    omega
  obtain ⟨p,hp⟩ := hp
  obtain ⟨b,_,hb,hready⟩ := hfirst.enable hp
  have hne : b.2 ≠ e.2 := by
    intro heq
    obtain ⟨a,ha,hab⟩ := I.first_one b.1
    have eq : a = b := Prod.ext hab ((hc a ha).trans heq.symm)
    exact hb (eq ▸ ha)
  let X := insert b I.first
  have hx : I.Reach X := .step hfirst hb hready
  have hxne : X ≠ T := by
    intro heq
    have hcard := ht.held_card
    rw [held_size,← heq,show X = insert b I.first from rfl,image_insert,hi] at hcard
    have hu : (insert b.2 ({e.2} : Finset (Agent n))).card = 2 := by simp [hne]
    omega
  have hbf : b.2 ≠ f.2 := by
    intro heq
    have hmem : b ∈ X := mem_insert_self _ _
    have hb' := hs.2 b (ht.contains hx hmem) heq
    exact hxne ((h.last_only ht hs hx).mp (hb' ▸ hmem))
  have hv : insert X {T} ⊆ visits (visits I.states e.2) b.2 := by
    intro Y hy
    rcases mem_insert.mp hy with h | h
    · subst Y
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_states.mpr hx,
        mem_image_of_mem _ (mem_insert_of_mem he)⟩,mem_image_of_mem _ (mem_insert_self _ _)⟩
    · rw [mem_singleton.mp h]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_states.mpr ht.reach,
        ht.covered _⟩,ht.covered _⟩
  exact ⟨b.2,hne,hbf,by simpa [hxne] using card_le_card hv⟩

/-- Guaranteed reward, using only the market size and its state count. -/
def floorReward (n s : ℕ) := if n ≤ 1 then 0 else if n = 2 then s-1 else s+1

theorem Protected.targets (h : I.Protected T) (ht : I.Terminal T) (hs : Sole T f) :
    ∃ L : List (Agent n), L.Nodup ∧ (∀ t ∈ L, t ≠ f.2) ∧
      floorReward n I.states.card ≤ reward I.states L := by
  by_cases hn : n ≤ 1
  · exact ⟨[],by simp [floorReward,hn]⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨a,ha,b,hb,hne,hab⟩ := h.duplicate ht hs hn'
  have har := h.not_initial ht hs hn' a ha
  by_cases hc : ∀ c ∈ I.first, c.2 = a.2
  · have hg := reward_common_first hc
    by_cases htwo : n = 2
    · refine ⟨[a.2],by simp,by simp [har],?_⟩
      simp only [reward,floorReward,if_neg hn,if_pos htwo]
      omega
    obtain ⟨s,hs',hsf,hs2⟩ := h.second_visit ht hs (by omega) ha hc
    refine ⟨[a.2,s],by simp [Ne.symm hs'],by simp [har,hsf],?_⟩
    simp only [reward,floorReward,if_neg hn,if_neg htwo]
    omega
  · push_neg at hc
    obtain ⟨c,hc,hca⟩ := hc
    have hcr := h.not_initial ht hs hn' c hc
    have hc' := reward_two ha hb hne hab hc
    have hpos : 0 < I.states.card := card_pos.mpr ⟨T,mem_states.mpr ht.reach⟩
    refine ⟨[a.2,c.2],by simp [Ne.symm hca],by simp [har,hcr],?_⟩
    unfold floorReward
    split_ifs <;> omega

end StableMatching.Market
