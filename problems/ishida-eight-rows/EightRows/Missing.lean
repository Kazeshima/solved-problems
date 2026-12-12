import EightRows.Occupied
import StateMaximum.Tail

/-!
The identities of the holders are constant across each capped grid.
This gives an exact formula at a missing suffix row by a sum over
single deletions. The result requires no special receiver priorities.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {B : Agent n → ℕ} {X : History n}
  {W U : Finset (Agent n)}

/-- This concerns which proposers are held. Neither their counters
nor the particular receivers holding them are prescribed. -/
theorem PrefixRun.holders_fixed (hx : I.PrefixRun B X) :
    I.holders X = I.holders (I.cappedRun B (I.inactive B X)) := by
  let K := I.inactive B X
  have stop := I.capped_stop B K
  have sub := hx.capped_subset (Subset.refl K)
  apply eq_of_subset_of_card_le
  · intro p hp
    have hk : p ∈ K := I.mem_inactive.mpr (.inl hp)
    by_contra hn
    have h := stop.filled hn
    rw [if_pos hk] at h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hv : e ∈ I.cappedRun B K := by
      rw [stop.reach.mem_iff_position,h]
      exact (hx.1.position_le (held_subset he)).trans (hx.2 _)
    apply hn
    refine mem_image.mpr ⟨e,mem_held.mpr ⟨hv,?_⟩,rfl⟩
    rintro ⟨g,hg,hge⟩
    exact (mem_held.mp he).2 ⟨g,sub hg,hge⟩
  · rw [stop.reach.holders_card,hx.1.holders_card,hx.occupied]

def availableOn (I : Market n) (W K : Finset (Agent n)) :=
  K \ I.holders (I.cappedRun (fun _ => W.card) K)

theorem PrefixRun.eligible_fixed (hx : I.PrefixRun (fun _ => W.card) X) :
    I.eligible W X = I.availableOn W (I.inactive (fun _ => W.card) X) := by
  rw [eligible,hx.holders_fixed]
  rfl

theorem Initial.top_weight (hw : I.Initial W) (hd : W.card < n) :
    (I.suffixClass W (I.remainder W)).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨I.completePrefix W,?_⟩
  ext X
  rw [suffixClass,mem_filter,mem_singleton,I.mem_prefixes]
  constructor
  · rintro ⟨hx,he⟩
    have hc := hw.eligible_card hx
    rw [he,hw.remainder_card] at hc
    have hK : I.inactive (fun _ => W.card) X = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,Fintype.card_fin]
      omega
    exact hx.inj (I.complete_prefix_run W) hK (I.complete_inactive W)
      (fun p hp => False.elim (hp (mem_univ p)))
  · rintro rfl
    exact ⟨I.complete_prefix_run W,rfl⟩

private theorem coatom_erase {K : Finset (Agent n)} (hs : K.card + 1 = n) :
    ∃ p, K = (univ : Finset (Agent n)).erase p := by
  have h : (univ \ K).card = 1 := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp h
  have hn := (mem_sdiff.mp (show p ∈ univ \ K by simp [hp])).2
  refine ⟨p,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact mem_erase.mpr ⟨fun h => hn (h ▸ hx),mem_univ x⟩
  · rw [card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin]
    omega

/-- Each deletion contributes one full grid or nothing. -/
theorem Initial.missing_weight (hw : I.Initial W)
    (hu : 0 < U.card) (hs : U.card + 1 + W.card = n) :
    (I.suffixClass W U).card =
      ∑ p : Agent n, if I.availableOn W (univ.erase p) = U
        then I.cappedTrials (fun _ => W.card) univ p else 0 := by
  let b := fun _ : Agent n => W.card
  let k := fun p : Agent n => (univ : Finset (Agent n)).erase p
  have ha : Set.MapsTo (I.inactive b) (↑(I.suffixClass W U)) (↑(univ.image k)) := by
    intro X hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    have hc := hw.eligible_card (I.mem_prefixes.mp hr)
    rw [he] at hc
    obtain ⟨p,hp⟩ := coatom_erase (K := I.inactive b X) (by unfold b; omega)
    exact mem_image.mpr ⟨p,mem_univ p,hp.symm⟩
  have inj : Set.InjOn k (↑(univ : Finset (Agent n))) := by
    intro p _ q _ h
    by_contra hn
    have hm : p ∈ k q := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [← h] at hm
    exact not_mem_erase p univ hm
  rw [card_eq_sum_card_fiberwise ha,sum_image inj]
  apply sum_congr rfl
  intro p _
  let F := (I.prefixes b).filter (fun X => I.inactive b X = k p)
  have he : ((I.suffixClass W U).filter (fun X => I.inactive b X = k p)) =
      F.filter (fun _ => I.availableOn W (k p) = U) := by
    ext X
    simp only [suffixClass,F,mem_filter]
    constructor
    · rintro ⟨⟨hp,hu⟩,hK⟩
      exact ⟨⟨hp,hK⟩,by rw [← hK,← (I.mem_prefixes.mp hp).eligible_fixed]; exact hu⟩
    · rintro ⟨⟨hp,hK⟩,hv⟩
      exact ⟨⟨hp,by rw [(I.mem_prefixes.mp hp).eligible_fixed,hK]; exact hv⟩,hK⟩
  have hc : F.card = I.cappedTrials b univ p := by
    unfold F
    have h : univ \ k p = {p} := by ext x; simp [k]
    rw [I.inactive_formula,h,prod_singleton,show insert p (k p) = univ from insert_erase (mem_univ p)]
  rw [he]
  change _ = if I.availableOn W (k p) = U then I.cappedTrials b univ p else 0
  by_cases h : I.availableOn W (k p) = U <;> simp [h,hc]

/-- If all rows reach the end of the block, each deletion that yields
the required eligible set contributes exactly d histories. -/
theorem Initial.missing_weight_full (hw : I.Initial W)
    (hu : 0 < U.card) (hs : U.card + 1 + W.card = n)
    (full : ∀ p, I.cappedTrials (fun _ => W.card) univ p = W.card) :
    (I.suffixClass W U).card =
      (univ.filter (fun p => I.availableOn W (univ.erase p) = U)).card * W.card := by
  rw [hw.missing_weight hu hs]
  simp_rw [full]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]

end StableMatching.Market
