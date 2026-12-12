import StateMaximum.Capped

/-!
For a fixed set of holders H the remaining counters are independent.
The side length for p outside H is its proposal count when only H and p
are present. No assumptions on tie-breaking or the existence of stable
matchings are required beyond the market's strict complete orders.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {X Y : History n} {H S : Finset (Agent n)}
  {p : Agent n} {c : Agent n → ℕ}

/-- Terminal history with only the proposers in `S` allowed to move. -/
def run (S : Finset (Agent n)) : History n :=
  (I.stopped_exists S (fun _ => 0)).choose

def trials (S : Finset (Agent n)) : Agent n → ℕ := pointers (I.run S)

theorem run_stopped (S : Finset (Agent n)) :
    I.Stopped S (fun _ => 0) (I.run S) :=
  (I.stopped_exists S (fun _ => 0)).choose_spec

@[simp] theorem run_holders (S : Finset (Agent n)) : I.holders (I.run S) = S := by
  refine Subset.antisymm ?_ (I.run_stopped S).holds
  intro p hp
  by_contra hn
  exact (not_lt_of_ge ((I.run_stopped S).bound p hn)) (holder_pos hp)

theorem trials_le (S : Finset (Agent n)) (p : Agent n) : I.trials S p ≤ S.card := by
  have h := (I.run_stopped S).reach.pointers_le p
  rwa [I.run_holders] at h

theorem trials_pos (hp : p ∈ S) : 0 < I.trials S p :=
  holder_pos (show p ∈ I.holders (I.run S) by rwa [I.run_holders])

variable {I}

theorem run_mono (I : Market n) (hs : H ⊆ S) : I.run H ⊆ I.run S := by
  apply (I.run_stopped S).contains (I.run_stopped H).reach
  exact fun p hp => (I.run_stopped H).bound p (fun h => hp (hs h))

theorem Reach.run_subset (hx : I.Reach X) (hs : S ⊆ I.holders X) : I.run S ⊆ X := by
  apply hx.stopped.contains (I.run_stopped S).reach
  intro p hp
  have h := (I.run_stopped S).bound p (fun h => hp (hs h))
  exact le_trans h (Nat.zero_le _)

theorem Reach.occupied (hx : I.Reach X) (hh : I.holders X = H) :
    X.image Prod.snd = (I.run H).image Prod.snd := by
  symm
  apply eq_of_subset_of_card_le (image_subset_image (hx.run_subset hh.ge))
  rw [← hx.holders_card,← (I.run_stopped H).reach.holders_card,I.run_holders,hh]

/-- Cap replay. Lower any of the free counters without changing which
proposers are held. Every occupied receiver stays occupied. -/
theorem Reach.lower (hx : I.Reach X) (hh : I.holders X = H)
    (hc : ∀ p, p ∉ H → c p ≤ pointers X p) :
    ∃ Y, I.Reach Y ∧ Y ⊆ X ∧ I.holders Y = H ∧
      ∀ p, p ∉ H → pointers Y p = c p := by
  obtain ⟨Y,hy⟩ := I.stopped_exists H c
  have sub : Y ⊆ X := by
    refine hx.stopped.contains hy.reach ?_
    rw [hh]
    exact fun p hp => le_trans (hy.bound p hp) (hc p hp)
  have heq : H = I.holders Y := by
    apply eq_of_subset_of_card_le hy.holds
    have h := hy.reach.holders_mono hx sub
    rwa [hh] at h
  exact ⟨Y,hy.reach,sub,heq.symm,fun p hp => hy.filled (heq ▸ hp)⟩

theorem Reach.free_lt (hx : I.Reach X) (hh : I.holders X = H) (hp : p ∉ H) :
    pointers X p < I.trials (insert p H) p := by
  let c : Agent n → ℕ := fun a => if a = p then pointers X p else 0
  have hc : ∀ a, a ∉ H → c a ≤ pointers X a := by
    intro a _
    by_cases h : a = p <;> simp [c,h]
  obtain ⟨Y,hy,_,hhy,fy⟩ := hx.lower hh hc
  obtain ⟨e,he,hn,hr⟩ := hy.enable (show p ∉ I.holders Y by rwa [hhy])
  have sub : insert e Y ⊆ I.run (insert p H) := by
    apply (I.run_stopped _).contains (.step hy hn hr)
    intro a ha
    obtain ⟨hap,haH⟩ := not_or.mp (mt mem_insert.mpr ha)
    rw [pointers_step hn,fy a haH]
    simp [c,he,hap,Ne.symm hap]
  have h := pointers_mono sub p
  rw [pointers_step hn,fy p hp] at h
  simpa [he,c,trials,Nat.lt_iff_add_one_le] using h

/-- All counter combinations below the restricted terminal counts exist. -/
theorem grid_exists (I : Market n)
    (hc : ∀ p, p ∉ H → c p < I.trials (insert p H) p) :
    ∃ X, I.Reach X ∧ I.holders X = H ∧ ∀ p, p ∉ H → pointers X p = c p := by
  obtain ⟨X,hx⟩ := I.stopped_exists H c
  have hs : I.holders X ⊆ H := by
    intro p hp
    by_contra hn
    have sub := hx.reach.run_subset (insert_subset hp hx.holds)
    exact (not_lt_of_ge (le_trans (pointers_mono sub p) (hx.bound p hn))) (hc p hn)
  exact ⟨X,hx.reach,Subset.antisymm hs hx.holds,
    fun p hp => hx.filled (fun h => hp (hs h))⟩

theorem Reach.grid_inj (hx : I.Reach X) (hy : I.Reach Y)
    (hh : I.holders X = H) (hh' : I.holders Y = H)
    (hc : ∀ p, p ∉ H → pointers X p = pointers Y p) : X = Y := by
  apply Subset.antisymm
  · apply hy.stopped.contains hx
    rw [hh']
    exact fun p hp => (hc p hp).le
  · apply hx.stopped.contains hy
    rw [hh]
    exact fun p hp => (hc p hp).ge

end StableMatching.Market
