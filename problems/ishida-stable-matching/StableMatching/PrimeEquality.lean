import StableMatching.Equality
import StableMatching.Events
import StableMatching.Blocks

/-!
Equality in the unrestricted lower bound already forces double primeness
when the total is at least 2n−1. The very last post-initial event can
occur in only one history, so a nontrivial product is impossible.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {T : History n} {f : Event n}

theorem Collision.last_unique (hc : I.Collision f) (ht : I.Terminal T)
    (hg : I.FullGrowth f T) (hq : 2*n-1 ≤ T.card) (hpos : n < T.card) :
    ∃ e ∈ T, ∀ X, I.Reach X → e ∈ X → X = T := by
  have heq : (T \ I.first).card = T.card-n := by rw [card_sdiff ht.first_subset,first_card]
  obtain ⟨Z,hz,_,hz'⟩ := ht.reach.truncate
    (show (T \ I.first).card-1 ≤ (T \ I.first).card by omega)
  have hl : (Z \ I.first).card < (T \ I.first).card := by omega
  have hsucc : (Z \ I.first).card+1 = (T \ I.first).card := by omega
  have hsize := hc.layer_formula ht hz hl
  rw [hg Z hz hl,hsucc,min_eq_left (by omega),show n-(n-1+1)=0 by omega,pow_zero] at hsize
  have hsub : ¬ T \ I.first ⊆ Z \ I.first := fun h => (not_le_of_gt hl) (card_le_card h)
  obtain ⟨e,he,hn⟩ := not_subset.mp hsub
  refine ⟨e,(mem_sdiff.mp he).1,?_⟩
  intro X hx hex
  have heX := mem_sdiff.mpr ⟨hex,(mem_sdiff.mp he).2⟩
  have hlt : ¬ (X \ I.first).card ≤ (Z \ I.first).card :=
    fun h => hn (hc.late_le hz hx h heX)
  have hle := card_le_card (sdiff_subset_sdiff (ht.contains hx) (Subset.refl I.first))
  have hm : X ∈ I.level (T \ I.first).card := mem_level.mpr ⟨hx,by omega⟩
  have ht' : T ∈ I.level (T \ I.first).card := mem_level.mpr ⟨ht.reach,rfl⟩
  obtain ⟨Y,hy⟩ := card_eq_one.mp hsize
  rw [hy,mem_singleton] at hm ht'
  exact hm.trans ht'.symm

theorem sharp_prime (hn : 0 < n) (ht : I.Terminal T) (hq : 2*n-1 ≤ T.card)
    (heq : I.states.card = bound n (T.card-n)) : I.DoublyPrime := by
  apply doublyPrime_iff.mpr
  apply ht.no_event_cut_iff.mpr
  intro A hsub hne hproper cut
  have hp := card_pos.mpr hne
  have hl : A.card < T.card := lt_of_not_ge (fun h => hproper (eq_of_subset_of_card_le hsub h))
  have hpos : n < T.card := by omega
  obtain h | ⟨f,hc,hg⟩ := (fixed_total_iff hn ht).mp heq
  · omega
  obtain ⟨e,he,hu⟩ := hc.last_unique ht hg hq hpos
  by_cases ha : e ∈ A
  · have h := cut T ∅ ht.reach .start
    rw [empty_sdiff,union_empty,inter_eq_right.mpr hsub] at h
    exact hproper (hu _ h ha)
  · have h := cut ∅ T .start ht.reach
    rw [empty_inter,empty_union] at h
    have hT := hu _ h (mem_sdiff.mpr ⟨he,ha⟩)
    obtain ⟨a,ha⟩ := hne
    have hm : a ∈ T \ A := by rw [hT]; exact hsub ha
    exact (mem_sdiff.mp hm).2 ha

end StableMatching.Market
