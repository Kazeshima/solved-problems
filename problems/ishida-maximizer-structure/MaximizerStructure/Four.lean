import MaximizerStructure.SharedSecond
import MaximizerStructure.Split
import MaximizerStructure.Shift
import MaximizerStructure.Intermediate

/-!
Sharp four-row bound without profile enumeration. At equality
all first choices come from one pair. Any bidder that proceeds
past its first choice has that same unordered pair at the top.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {A : Market 4} {T : History 4} {t : Agent 4}

theorem duplicate_entries (h : A.Protected T) (ht : A.Terminal T) :
    (A.occupancy 2).card ≤ 33 := by
  obtain ⟨f,hf⟩ := ht.sole_exists (by decide)
  obtain ⟨a,ha,b,hb,hne,he⟩ := h.duplicate ht hf (by decide)
  have han := A.target_of_position (r := 0) (first_iff_position.mp ha)
  have hbn := A.target_of_position (r := 0) (first_iff_position.mp hb)
  exact two_upper_duplicate (p := a.1) (q := b.1) (fun h => hne (Prod.ext h he))
    (han.trans (he.trans hbn.symm))

theorem common_third (hc : ∀ p, A.target 0 p = t) :
    (A.occupancy 3).card ≤ 11 := by
  obtain ⟨w,h,_⟩ := common_column hc
  have hv := A.trials_cap_four (tri w)
  rw [card_tri] at hv
  have hh : (A.occupancy 3).card = ∑ p, A.trials univ p := A.penultimate (by decide)
  rw [hh,← add_sum_erase _ _ (mem_univ w)]
  unfold tri at hv
  omega

theorem triple_starters (hk : (A.starters t).card = 3) :
    (A.occupancy 2).card ≤ 31 := by
  have hs : (univ \ A.starters t).card = 1 := by
    rw [card_sdiff (subset_univ _),hk]
    simp
  obtain ⟨d,hd⟩ := card_eq_one.mp hs
  apply triple_cap (d := d) (t := t)
  intro p hp
  apply A.mem_starters.mp
  refine by_contra fun hn => hp ?_
  apply mem_singleton.mp
  rw [← hd]
  exact mem_sdiff.mpr ⟨mem_univ _,hn⟩

theorem all_starters (hk : (A.starters t).card = 4) :
    ∀ q, A.target 0 q = t := by
  have he := eq_univ_of_card (s := A.starters t) (by simpa using hk)
  exact fun q => A.mem_starters.mp (he.symm ▸ mem_univ q)

def UsesPair (A : Market 4) (W : Finset (Agent 4)) : Prop :=
  W.card = 2 ∧ ∀ p, A.target 0 p ∈ W ∧
    (2 ≤ A.trials univ p → A.pairTop p = W)

theorem used_pair_common (hc : ∀ p, A.target 0 p = t)
    (hbig : 24 ≤ (A.occupancy 2).card) : ∃ W, A.UsesPair W := by
  obtain ⟨w,h,hw⟩ := common_column hc
  obtain ⟨q,hq⟩ := (show (tri w).Nonempty from card_pos.mp (by simp))
  refine ⟨A.pairTop q,A.card_pairTop _,fun p => ⟨?_,?_⟩⟩
  · rw [hc p,← hc q]
    exact A.first_pairTop q
  · intro hp
    have hp' : p ≠ w := fun he => by rw [he,h] at hp; contradiction
    rw [pairTop,pairTop,hc,hc,common_second hc hbig hw hp' (mem_tri.mp hq)]

theorem full_four (h : A.Protected T) (ht : A.Terminal T) (hbig : 52 ≤ A.states.card) :
    A.states.card = 52 ∧ ∃ W, A.UsesPair W := by
  obtain ⟨f,hf⟩ := ht.sole_exists (by decide)
  obtain ⟨t,hk⟩ := h.starters_large ht hf
  have hku : (A.starters t).card ≤ 4 := by simpa using card_le_univ (A.starters t)
  have hsum : A.states.card = (A.occupancy 0).card + (A.occupancy 1).card +
      (A.occupancy 2).card + (A.occupancy 3).card + (A.occupancy 4).card := by
    rw [A.occupancy_sum]
    norm_num [sum_range_succ]
  have hlast : (A.occupancy 4).card ≤ 1 := A.occupancy_upper 4
  by_cases hall : (A.starters t).card = 4
  · have hc := all_starters hall
    have h1 := A.at_most_one
    have h2 := common_cap hc
    have h3 := common_third hc
    have hu : 24 ≤ (A.occupancy 2).card := by omega
    have h3' := exact_penultimate hc hu
    exact ⟨by omega,used_pair_common hc hu⟩
  have hl := A.split_low t
  have h3 : 1 * (A.occupancy 3).card ≤ 13 := A.occupancy_moment 3
  have hh : (A.occupancy 0).card + (A.occupancy 1).card ≤ 9 ∧
      (A.occupancy 0).card + (A.occupancy 1).card + (A.occupancy 2).card ≤ 40 := by
    have hor : (A.starters t).card = 2 ∨ (A.starters t).card = 3 := by omega
    rcases hor with h2 | h3
    · have hcap := duplicate_entries h ht
      rw [h2] at hl
      omega
    · have hcap := triple_starters h3
      rw [h3] at hl
      omega
  have hm := medium_two (I := A) (by omega)
  have hu : 30 ≤ (A.occupancy 2).card := by omega
  have h3' := A.many_two hu
  obtain ⟨_,_,hi,hj,hn⟩ := A.two_rich hu
  obtain ⟨W,hw⟩ := hi.shared hj hn
  exact ⟨by omega,W,by rw [← hw 0,A.card_pairTop],
    fun p => ⟨by rw [← hw p]; exact A.first_pairTop _,fun _ => hw p⟩⟩

end StableMatching.Market

namespace StateMaximum

theorem exact_four : maximum 4 = 52 := by
  obtain ⟨A,ha⟩ := maximum_attained 4
  obtain ⟨T,ht⟩ := A.terminal_exists
  have hbig := M_four.1.trans ha.ge
  exact ha.symm.trans (full_four (optimal_protected ha ht) ht hbig).1

theorem four_structure {A : Market 4} (ha : A.states.card = maximum 4) :
    ∃ W, A.UsesPair W := by
  obtain ⟨T,ht⟩ := A.terminal_exists
  exact (full_four (optimal_protected ha ht) ht (M_four.1.trans ha.ge)).2

/-- Characterization of the admissible nonnegative real shifts. -/
theorem admissible_iff {c : ℝ} (hc : 0 ≤ c) :
    Admissible c ↔ c ≤ Real.sqrt 86 - 8 := by
  refine ⟨fun h => ?_,admissible hc⟩
  have hs := h 1 3 (by decide) (by decide) (by decide)
  norm_num [M_one,exact_three,exact_four] at hs
  have hsq : (Real.sqrt 86)^2 = 86 := Real.sq_sqrt (by norm_num)
  by_contra! hbig
  have ht : Real.sqrt 86 < c+8 := by linarith
  have hu := mul_self_lt_mul_self (Real.sqrt_nonneg _) ht
  nlinarith

end StateMaximum
