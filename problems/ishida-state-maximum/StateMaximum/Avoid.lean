import StateMaximum.PrefixCount

/-!
Forcing a set of proposers to remain silent is equivalent to changing
their caps to zero. This supplies all intersection counts for imposing
support conditions on a capped grid.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (B : Agent n → ℕ) (K U : Finset (Agent n))

def silent (X : History n) (U : Finset (Agent n)) : Prop :=
  ∀ p ∈ U, pointers X p = 0

def dropCaps : Agent n → ℕ := fun p => if p ∈ U then 0 else B p

def volume (S : Finset (Agent n)) : ℕ :=
  ∏ p ∈ S \ K, I.cappedTrials B (insert p K) p

def avoid : ℕ := if Disjoint K U then 1 else 0

private theorem dropped_iff (hb : ∀ p, 0 < B p) (hu : Disjoint K U) (X : History n) :
    (I.PrefixRun B X ∧ I.inactive B X = K ∧ silent X U) ↔
      I.PrefixRun (dropCaps B U) X ∧ I.inactive (dropCaps B U) X = K ∪ U := by
  constructor
  · rintro ⟨⟨hx,hc⟩,hk,hs⟩
    refine ⟨⟨hx,?_⟩,?_⟩
    · intro p
      by_cases hp : p ∈ U
      · simp [dropCaps,hp,hs _ hp]
      · simpa [dropCaps,hp] using hc p
    · ext p
      rw [← hk]
      by_cases hp : p ∈ U
      · simp [dropCaps,I.mem_inactive,hp,hs _ hp]
      · simp [dropCaps,I.mem_inactive,hp]
  · rintro ⟨⟨hx,hc⟩,hk⟩
    have hs : silent X U := by
      intro p hp
      simpa [dropCaps,hp] using hc p
    refine ⟨⟨hx,?_⟩,?_,hs⟩
    · intro p
      exact le_trans (hc p) (by unfold dropCaps; split <;> simp)
    · ext p
      by_cases hp : p ∈ U
      · have hn : p ∉ K := fun h => disjoint_left.mp hu h hp
        have hn' : p ∉ I.holders X := fun h =>
          (not_lt_of_ge (hs _ hp).le) (holder_pos h)
        simp [I.mem_inactive,hn,hn',hs _ hp,(hb p).ne]
      · have h : p ∈ I.inactive (dropCaps B U) X ↔ p ∈ K ∪ U := by rw [hk]
        simpa [I.mem_inactive,dropCaps,hp] using h

private theorem dropped_trials (hu : Disjoint K U) (p : Agent n) (hp : p ∉ U) :
    I.cappedTrials (dropCaps B U) (insert p (K ∪ U)) p =
      I.cappedTrials B (insert p K) p := by
  have he : (fun a => if a ∈ insert p (K ∪ U) then dropCaps B U a else 0) =
      fun a => if a ∈ insert p K then B a else 0 := by
    funext a
    by_cases ha : a ∈ U
    · by_cases hk : a ∈ K
      · exact False.elim (disjoint_left.mp hu hk ha)
      · have hn : a ≠ p := by rintro rfl; contradiction
        simp [ha,hk,hn,dropCaps]
    · simp [ha,dropCaps]
  exact congrArg (fun c => pointers (I.stopped_exists ∅ c).choose p) he

theorem silent_formula (hb : ∀ p, 0 < B p) :
    ((I.prefixes B).filter (fun X => I.inactive B X = K ∧ silent X U)).card =
      avoid K U * I.volume B K (univ \ U) := by
  by_cases hu : Disjoint K U
  · have he : (I.prefixes B).filter (fun X => I.inactive B X = K ∧ silent X U) =
        (I.prefixes (dropCaps B U)).filter
          (fun X => I.inactive (dropCaps B U) X = K ∪ U) := by
      ext X
      simp only [mem_filter,I.mem_prefixes]
      exact I.dropped_iff B K U hb hu X
    rw [he,I.inactive_formula,avoid,if_pos hu,one_mul,volume]
    have hset : univ \ (K ∪ U) = (univ \ U) \ K := by ext; simp; tauto
    rw [hset]
    exact prod_congr rfl fun p hp => I.dropped_trials B K U hu p
      (mem_sdiff.mp (mem_sdiff.mp hp).1).2
  · rw [avoid,if_neg hu,zero_mul,card_eq_zero]
    apply Subset.antisymm _ (empty_subset _)
    intro X hx
    exfalso
    obtain ⟨_,hk,hs⟩ := mem_filter.mp hx
    apply hu
    apply disjoint_left.mpr
    intro p hp hpu
    rw [← hk] at hp
    rcases I.mem_inactive.mp hp with hf | hc
    · exact (not_lt_of_ge (hs _ hpu).le) (holder_pos hf)
    · exact (not_lt_of_ge (hs _ hpu).le) (hc.symm ▸ hb p)

end StableMatching.Market
