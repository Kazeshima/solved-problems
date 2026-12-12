import EightRows.Witness

/-!
Reusable certificate for the sharp examples by first-choice partition.
Each table entry records a lower certificate and an upper assignment.
The same proof supports all the eight-row histograms.
-/

open Finset
open StableMatching
open StateMaximum

namespace EightRows

/-- In receiver order, the number of proposers ranking each receiver first. -/
def firstSizes (I : Market 8) : List ℕ :=
  List.ofFn fun r : Agent 8 => (univ.filter fun p : Agent 8 =>
    ∀ s, I.ask (p,r) ≤ I.ask (p,s)).card

/-- Record the labelled first-choice multiplicities as well as total and layers. -/
def Realizes (I : Market 8) (first : List ℕ) (total : ℕ) (levels : List ℕ) :=
  firstSizes I = first ∧ I.states.card = total ∧
    ∀ h ∈ range 9, (I.occupancy h).card = levels.getD h 0

/-- Indexed by the membership mask. The lower certificate consists of
the assignment to the holder set and the widths minus one outside it.
The upper assignment is for the restricted run on the holder set alone. -/
abbrev Evidence := List ((ℕ × ℕ) × ℕ)

def below (t : Evidence) : Table := fun i => (t.getD i ((0,0),0)).1
def above (t : Evidence) : ℕ → ℕ := fun i => (t.getD i ((0,0),0)).2

theorem of_evidence (I : Market 8) (first : List ℕ) (total : ℕ)
    (levels : List ℕ) (t : Evidence)
    (hf : firstSizes I = first)
    (hi : ∀ e, I.position e = I.ask e + 1)
    (hl : ∀ H ∈ (univ : Finset (Agent 8)).powerset, check I (below t) H)
    (hs : (∑ H ∈ (univ : Finset (Agent 8)).powerset, estimate (below t) H) = total)
    (hu : ∀ H ∈ (univ : Finset (Agent 8)).powerset, check I (fun i => (above t i,0)) H)
    (ho : ∀ h ∈ range 9, upperLayer I (above t) h = levels.getD h 0)
    (he : (∑ h ∈ range 9, levels.getD h 0) = total) :
    Realizes I first total levels := by
  have high : ∀ h ∈ range 9, (I.occupancy h).card ≤ levels.getD h 0 := by
    intro h hh
    rw [← ho h hh]
    exact upperLayer_bound (above t) hi hu h
  have exactTotal : I.states.card = total := by
    refine le_antisymm ?_ (certificate_bound I (below t) total hi hl hs)
    rw [I.occupancy_sum]
    exact (sum_le_sum high).trans he.le
  refine ⟨hf,exactTotal,(sum_eq_sum_iff_of_le high).mp ?_⟩
  rw [← I.occupancy_sum,exactTotal,he]

theorem example44 : Realizes witness8 [4,4,0,0,0,0,0,0] 35764
    [1,30,766,18538,12127,3705,557,39,1] := by
  exact ⟨by decide +kernel,witness8_exact,witness8_histogram⟩

end EightRows
