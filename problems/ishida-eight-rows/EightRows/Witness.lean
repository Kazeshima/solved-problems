import StateMaximum.Eight
import StateMaximum.Collisions
import StateMaximum.Upper

/-!
For the witness from the companion paper, upper-bound every restricted
terminal rank by a protecting assignment with no additional proposers.
Combined with the earlier lower certificate this gives the exact
occupancy histogram. All finite checks use kernel reduction.
-/

open Finset
open StableMatching
namespace StateMaximum
variable {n : ℕ} {I : Market n} {S : Finset (Agent n)} {p : Agent n}

/-- An assigned receiver bounds the terminal rank of its row from above. -/
theorem rank_of_protection {μ : Agent n → Agent n} (hp : p ∈ S)
    (hμ : I.Protects S μ (fun _ => 0))
    (index : ∀ e, I.position e = I.ask e + 1) :
    I.trials S p ≤ I.ask (p,μ p) + 1 := by
  have hx := I.run_stopped S
  have hh : p ∈ I.holders (I.run S) := by rwa [I.run_holders]
  obtain ⟨e,he,rfl⟩ := mem_image.mp hh
  have h := hμ.permitted hx.reach hx.bound (Market.held_subset he)
  rw [Market.Permitted,if_pos hp] at h
  rw [Market.trials,hx.reach.held_position he,index]
  exact Nat.add_le_add_right h _

def trialCap (I : Market n) (u : ℕ → ℕ) (S : Finset (Agent n)) (p : Agent n) :=
  I.ask (p,assignment (u (mask S)) p) + 1

def upperLayer (I : Market n) (u : ℕ → ℕ) (h : ℕ) :=
  ∑ H ∈ powersetCard h (univ : Finset (Agent n)), ∏ p ∈ univ \ H, trialCap I u (insert p H) p

theorem upperLayer_bound (u : ℕ → ℕ)
    (index : ∀ e, I.position e = I.ask e + 1)
    (valid : ∀ H ∈ (univ : Finset (Agent n)).powerset, check I (fun i => (u i,0)) H)
    (h : ℕ) :
    (I.occupancy h).card ≤ upperLayer I u h := by
  rw [I.occupancy_formula]
  apply sum_le_sum
  intro H _
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p _
  let S := insert p H
  have hs : I.Protects S (assignment (u (mask S))) (fun _ => 0) := by
    intro q r hq
    apply valid S (mem_powerset.mpr (subset_univ _)) q r
    rw [Market.Permitted,index] at hq
    by_cases h : q ∈ S
    · simpa only [h, ↓reduceIte] using hq
    · simp [h] at hq
  exact rank_of_protection (mem_insert_self _ _) hs index

/-- Entry i packs the assigned receivers of the rows in mask i in
base eight. Digits for missing rows are unused. -/
private def partners8 (i : ℕ) : ℕ :=
  ([
    0, 0, 0, 16, 0, 64, 64, 80,
    0, 512, 512, 528, 512, 1088, 1088, 1224,
    4096, 4096, 4096, 4112, 4096, 8256, 8256, 139,
    4096, 8704, 8704, 1035, 8704, 1217, 1224, 1228,
    32768, 32768, 32768, 32784, 32768, 65600, 65600, 139,
    32768, 66048, 66048, 1035, 66048, 1217, 1224, 1228,
    69632, 69632, 69632, 8203, 69632, 12417, 12424, 12428,
    69632, 13313, 13320, 13324, 13376, 13569, 13576, 13581,
    262144, 262144, 262144, 262160, 262144, 524352, 524352, 139,
    262144, 524800, 524800, 1035, 524800, 1217, 1224, 1228,
    528384, 528384, 528384, 8203, 528384, 12417, 12424, 12428,
    528384, 13313, 13320, 13324, 13376, 13569, 13576, 13581,
    557056, 557056, 557056, 65547, 557056, 98433, 98440, 98444,
    557056, 99329, 99336, 99340, 99392, 99585, 99592, 99597,
    69632, 106497, 106504, 106508, 106560, 114817, 114824, 114829,
    107008, 115713, 115720, 115725, 115776, 116033, 116040, 116046,
    2097152, 2097152, 2097152, 2097168, 2097152, 66, 80, 139,
    2097152, 514, 528, 1035, 1088, 1217, 1224, 1228,
    4096, 4098, 4112, 8203, 8256, 4194497, 4194504, 4194508,
    8704, 4195841, 4195848, 4195852, 4195904, 4196097, 4196104, 4196109,
    32768, 32770, 32784, 65547, 65600, 4194497, 4194504, 4194508,
    66048, 4195841, 4195848, 4195852, 4195904, 4196097, 4196104, 4196109,
    69632, 4206593, 4206600, 4206604, 4206656, 4206849, 4206856, 4206861,
    4207104, 4208641, 4208648, 4208653, 4208704, 4208961, 4208968, 4208974,
    262144, 262146, 262160, 4194315, 524352, 4194497, 4194504, 4194508,
    524800, 4195841, 4195848, 4195852, 4195904, 4196097, 4196104, 4196109,
    528384, 4206593, 4206600, 4206604, 4206656, 4206849, 4206856, 4206861,
    4207104, 4208641, 4208648, 4208653, 4208704, 4208961, 4208968, 4208974,
    557056, 4292609, 4292616, 4292620, 4292672, 4292865, 4292872, 4292877,
    4293120, 4294657, 4294664, 4294669, 4294720, 4294977, 4294984, 4294990,
    4296704, 4308993, 4309000, 4309005, 4309056, 4309313, 4309320, 4309326,
    4309504, 4311553, 4311560, 4311566, 4311616, 4311937, 4311944, 4311951
  ] : List ℕ).getD i 0

def counts8 (h : ℕ) : ℕ :=
  [1,30,766,18538,12127,3705,557,39,1].getD h 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness8_upper :
    ∀ h ∈ range 9, (witness8.occupancy h).card ≤ counts8 h := by
  have hi : ∀ e, witness8.position e = witness8.ask e + 1 := by decide +kernel
  have hc : ∀ H ∈ (univ : Finset (Agent 8)).powerset,
      check witness8 (fun i => (partners8 i,0)) H := by decide +kernel
  have hn : ∀ h ∈ range 9, upperLayer witness8 partners8 h = counts8 h := by decide +kernel
  intro h hh
  rw [← hn h hh]
  exact upperLayer_bound partners8 hi hc h

theorem witness8_exact : witness8.states.card = 35764 := by
  refine le_antisymm ?_ witness8_lower
  rw [witness8.occupancy_sum]
  exact (sum_le_sum witness8_upper).trans (by decide +kernel)

theorem witness8_histogram :
    ∀ h ∈ range 9, (witness8.occupancy h).card = counts8 h := by
  apply (sum_eq_sum_iff_of_le witness8_upper).mp
  rw [← witness8.occupancy_sum,witness8_exact]
  decide +kernel

end StateMaximum
