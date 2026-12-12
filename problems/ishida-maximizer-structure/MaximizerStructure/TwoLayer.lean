import MaximizerStructure.Shared
import MaximizerStructure.Star

/-!
Large two-holder counts force a common top pair. At the endpoint
of the energy bound the array would also be symmetric. A pair of
rows with the same first choices rules out that endpoint.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (I : Market 4) {i j p q t : Agent 4} {W : Finset (Agent 4)}

theorem two_rich (h : 30 ≤ (I.occupancy 2).card) :
    ∃ i j, I.Rich i ∧ I.Rich j ∧ i ≠ j := by
  by_contra hn
  have hh : (∑ i, I.energy i) ≤ (4-1)*14+17 := by
    have hu := single_exception univ I.energy (by decide : 14 ≤ (17 : ℕ))
      (fun i _ => I.energy_max i) (by
        intro i _ j _ hi hj
        have h1 : I.Rich i := by_contra fun h => (not_le_of_gt hi) (I.energy_weak h)
        have h2 : I.Rich j := by_contra fun h => (not_le_of_gt hj) (I.energy_weak h)
        exact by_contra fun h => hn ⟨i,j,h1,h2,h⟩)
    simpa using hu
  have := I.energy_bound
  omega

theorem many_two (h : 30 ≤ (I.occupancy 2).card) : (I.occupancy 3).card ≤ 11 := by
  obtain ⟨_,_,hi,hj,hn⟩ := I.two_rich h
  obtain ⟨_,hw⟩ := hi.shared hj hn
  exact I.shared_cap hw

theorem saturation (h : 34 ≤ (I.occupancy 2).card) :
    (∀ i, I.Rich i) ∧ (∀ i j, I.cell i j = I.cell j i) := by
  constructor
  · intro i
    refine by_contra fun hn => ?_
    have hu := I.energy_bound
    rw [← add_sum_erase _ _ (mem_univ i)] at hu
    have hv : (∑ j ∈ tri i, I.energy j) ≤ ∑ _ ∈ tri i, 17 :=
      sum_le_sum fun j _ => I.energy_max j
    simp at hv
    have hh := I.energy_weak hn
    unfold tri at hv
    omega
  · intro i j
    refine by_contra fun hn => ?_
    have hu := I.energy_strict hn
    have hv : (∑ j, I.energy j) ≤ ∑ _ : Agent 4, 17 :=
      sum_le_sum fun j _ => I.energy_max j
    simp at hv
    omega

variable {I}

theorem Rich.loser (hi : I.Rich i) (hp : p ≠ i) (hq : q ≠ i)
    (ht : I.target 1 p = I.target 1 q) (hl : I.priority 1 p < I.priority 1 q) :
    I.cell i p = 3 := by
  have hs : ∀ a ≠ i, a ∈ tri i ∩ I.frontier 1 (tri i) := by
    intro a ha
    have hm := mem_tri.mpr ha
    refine mem_inter.mpr ⟨hm,I.mem_frontier.mpr ?_⟩
    rw [insert_eq_of_mem hm]
    exact hi.2 a hm
  have hh := (mem_inter.mp (I.frontier_advance (by decide : 1 < 4)
    (hs p hp) (hs q hq) ht hl)).2
  rw [I.mem_frontier,insert_eq_of_mem (mem_tri.mpr hp)] at hh
  exact le_antisymm (I.cell_max _ _) hh

theorem asymmetric (hr : ∀ i, I.Rich i) (hs : ∀ i j, I.cell i j = I.cell j i)
    (ht : I.target 1 p = I.target 1 q) (hl : I.priority 1 p < I.priority 1 q) : False := by
  obtain ⟨i,_,hpi,hqi,_⟩ := large_omit (S := (univ : Finset (Agent 4))) (by simp) p q q
  obtain ⟨j,_,hpj,hqj,hij⟩ := large_omit (S := (univ : Finset (Agent 4))) (by simp) p q i
  have hu := (hs p i).trans ((hr i).loser hpi hqi ht hl)
  have hv := (hs p j).trans ((hr j).loser hpj hqj ht hl)
  exact hij (I.cell_unique hu hv)

theorem second_same (hp : I.pairTop p = I.pairTop q) (ht : I.target 0 p = I.target 0 q) :
    I.target 1 p = I.target 1 q := by
  have hm := I.second_pairTop p
  rw [hp,pairTop,mem_insert,mem_singleton,← ht] at hm
  exact hm.resolve_left (I.first_ne_second p).symm

theorem two_upper_duplicate (hpq : p ≠ q) (ht : I.target 0 p = I.target 0 q) :
    (I.occupancy 2).card ≤ 33 := by
  by_contra! h
  obtain ⟨hr,hs⟩ := I.saturation h
  obtain ⟨W,hw⟩ := (hr 0).shared (hr 1) (by decide)
  have hv := second_same ((hw p).trans (hw q).symm) ht
  rcases lt_trichotomy (I.priority 1 p) (I.priority 1 q) with hl | he | hl
  · exact asymmetric hr hs hv hl
  · exact hpq (I.priority_inj hv he)
  · exact asymmetric hr hs hv.symm hl

end StableMatching.Market
