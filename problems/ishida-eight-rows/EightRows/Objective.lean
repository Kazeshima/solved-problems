import EightRows.Words

/-!
The numeric objective expressed only in terms of visible words.
The upper bound requires no receiver priorities or full completions.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Words

variable {V : Words 8} {I : Market 8} {h b : ℕ}

def envelope (V : Words 8) (h b : ℕ) :=
  (12 + ∑ S ∈ upperSets 8 (h+1), (V.profiles S).sup (profileScore h b 12 S)) / 12

def layer (V : Words 8) (h : ℕ) :=
  min (V.envelope h 3) (min (V.envelope h 4) (V.envelope h h))

def high (V : Words 8) := ∑ h ∈ Icc 4 8, V.layer h

theorem Reads.envelope_bound (hv : V.Reads I) (hh : 4 ≤ h) (b : ℕ) :
    (I.occupancy h).card ≤ V.envelope h b := by
  have hp := profile_envelope_eight I hh b V.profiles
    (fun S hs => hv.cover (card_pos.mp (lt_of_lt_of_le (Nat.succ_pos h)
      (mem_upperSets.mp hs))))
  unfold envelope
  omega

theorem Reads.layer_bound (hv : V.Reads I) (hh : 4 ≤ h) :
    (I.occupancy h).card ≤ V.layer h :=
  le_min (hv.envelope_bound hh 3)
    (le_min (hv.envelope_bound hh 4) (hv.envelope_bound hh h))

/-- The sum of the five upper layers. The right side depends only
on the prefixes up to, but excluding, the first unnamed receiver. -/
theorem Reads.high_bound (hv : V.Reads I) :
    (∑ h ∈ Icc 4 8, (I.occupancy h).card) ≤ V.high :=
  sum_le_sum fun _ hh => hv.layer_bound (mem_Icc.mp hh).1

end StableMatching.Market.Words
