import MaximizerStructure.Worst
import MaximizerStructure.Mixed

/-!
Select at most three targets. Rewards use sixteenths of a state as
units, so only natural-number inequalities occur at this stage.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a b e f : Event n} {T : History n}

def scaledFloor (n s : ℕ) :=
  if n ≤ 2 then 16 * floorReward n s else if n = 3 then 18*s else 21*s

theorem Protected.common (h : I.Protected T) (ht : I.Terminal T) (hf : Sole T f)
    (hn : 3 ≤ n) (h3 : n = 3 → 15 ≤ I.states.card)
    (h4 : 4 ≤ n → 32 ≤ I.states.card)
    (hall : ∀ a ∈ I.first, ∀ b ∈ I.first, a.2 = b.2) :
    ∃ L : List (Agent n), L.Nodup ∧ (∀ t ∈ L, t ≠ f.2) ∧
      scaledFloor n I.states.card ≤ 16 * reward I.states L := by
  obtain ⟨e,he,hmin⟩ := exists_min_image I.first I.keep
    (card_pos.mp (by simpa using show 0 < n by omega))
  obtain ⟨s,hs⟩ := I.position_exists e.1 1 (by omega)
  let b := (e.1,s)
  have hb : I.position b = 2 := hs
  have hn' : e ≠ b := fun heq => by
    have := first_iff_position.mp he
    rw [heq,hb] at this
    contradiction
  have hes : e.2 ≠ s := fun heq => hn' (Prod.ext rfl heq)
  have he' : e.2 ≠ f.2 := h.not_initial ht hf (by omega) _ he
  have hbeat : ∀ a ∈ I.first, a ≠ e → I.Beats a e := by
    intro a ha hne
    have hr := hall _ ha _ he
    exact ⟨hr,lt_of_le_of_ne (hmin _ ha) (fun heq => hne (I.keep_inj hr heq.symm))⟩
  have hsec : b ∈ T := by
    obtain ⟨c,hc,d,hd,hcd,_⟩ := h.duplicate ht hf (by omega)
    have hex : ∃ a ∈ I.first, a ≠ e := by
      by_cases heq : c = e
      · exact ⟨d,hd,heq ▸ hcd.symm⟩
      · exact ⟨c,hc,heq⟩
    obtain ⟨a,ha,hae⟩ := hex
    exact ht.closed (second_ready hb he rfl (hbeat _ ha hae)
      (ht.first_subset he) (ht.first_subset ha))
  have hs' : s ≠ f.2 := by
    intro heq
    have hf' := hf.2 b hsec heq
    have hfull : Exhausts T f.1 := h.full ht hf
    obtain ⟨r,hr⟩ := I.position_exists f.1 2 (by omega)
    rw [hf'] at hb
    by_cases hrf : r = f.2
    · rw [hrf,Prod.mk.eta,hb] at hr
      contradiction
    · have := I.position_strict (hfull.earlier ht (hf.held I) hrf)
      omega
  have h1 := reward_common_first (t := e.2) (fun a ha => hall a ha e he)
  have h2 := together_second he hb rfl hbeat
  change I.states.card ≤ 3 * (visits (visits I.states e.2) s).card + 2 at h2
  by_cases hn3 : n = 3
  · refine ⟨[e.2,s],by simp [hes],by simp [he',hs'],?_⟩
    have := h3 hn3
    simp only [reward,scaledFloor,if_neg (by omega : ¬n ≤ 2),if_pos hn3]
    omega
  have hn4 : 4 ≤ n := by omega
  obtain ⟨t,_,het,hst,hft⟩ := large_omit (S := (univ : Finset (Agent n)))
    (by simpa using hn4) e.2 s f.2
  have h3' : 0 < (visits (visits (visits I.states e.2) s) t).card :=
    card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_states.mpr ht.reach,ht.covered _⟩,ht.covered _⟩,ht.covered _⟩⟩
  have := h4 hn4
  refine ⟨[e.2,s,t],by simp [hes,het,hst],by simp [he',hs',hft.symm],?_⟩
  simp only [reward,scaledFloor,if_neg (by omega : ¬n ≤ 2),if_neg hn3]
  omega

theorem Protected.payout (h : I.Protected T) (ht : I.Terminal T) (hf : Sole T f)
    (h3 : n = 3 → 15 ≤ I.states.card) (h4 : 4 ≤ n → 32 ≤ I.states.card) :
    ∃ L : List (Agent n), L.Nodup ∧ (∀ t ∈ L, t ≠ f.2) ∧
      scaledFloor n I.states.card ≤ 16 * reward I.states L := by
  by_cases hn : n ≤ 2
  · obtain ⟨L,hl,hr,hg⟩ := h.targets ht hf
    exact ⟨L,hl,hr,by rw [scaledFloor,if_pos hn]; omega⟩
  obtain ⟨u,hu,v,hv,huv,hr⟩ := h.duplicate ht hf (by omega)
  by_cases hall : ∀ a ∈ I.first, u.2 = a.2
  · exact h.common ht hf (by omega) h3 h4 (fun a ha b hb => (hall _ ha).symm.trans (hall _ hb))
  push_neg at hall
  obtain ⟨a,ha,hne⟩ := hall
  by_cases hn3 : n = 3
  · have h1 := h.not_initial ht hf (by omega) _ hu
    have h2 := h.not_initial ht hf (by omega) _ ha
    refine ⟨[u.2,a.2],by simp [hne],by simp [h1,h2],?_⟩
    have := reward_two hu hv huv hr ha
    rw [scaledFloor,if_neg hn,if_pos hn3]
    omega
  rw [scaledFloor,if_neg hn,if_neg hn3]
  exact h.mixed ht hf (by omega) hu hv ha huv hr hne

end StableMatching.Market
