import StateMaximum.Continuation
import StateMaximum.Transfer

/-!
Weight the capped grids by bounds on the possible suffix markets.
The promoted-prefix upper bound allows arbitrary original tail rankings.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (d : ℕ) (M : ℕ → ℕ)

/-- Universal prefix bound using any valid upper bound on the sizes
of balanced suffix markets. -/
def weighted : ℕ :=
  ∑ K ∈ (univ : Finset (Agent n)).powerset,
    (∏ p ∈ univ \ K, I.cappedTrials (fun _ => d) (insert p K) p) * M (K.card - d)

theorem weighted_eq :
    I.weighted d M = ∑ P ∈ I.prefixes (fun _ => d),
      M ((I.inactive (fun _ => d) P).card - d) := by
  let B : Agent n → ℕ := fun _ => d
  have h : Set.MapsTo (I.inactive B) (↑(I.prefixes B))
      (↑(univ : Finset (Agent n)).powerset) :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro K _
  change (∏ p ∈ univ \ K, I.cappedTrials B (insert p K) p) * M (K.card-d) = _
  rw [← I.inactive_formula]
  let T := (I.prefixes B).filter (fun P => I.inactive B P = K)
  calc
    _ = ∑ _P ∈ T, M (K.card - d) := by simp [T]
    _ = _ := by
      apply sum_congr rfl
      intro P hp
      have he := (mem_filter.mp hp).2
      change M (K.card-d) = M ((I.inactive B P).card-d)
      rw [he]

variable {I M d} {J : Market n} {W : Finset (Agent n)}

theorem Initial.weighted_upper (hw : I.Initial W)
    (bound : ∀ j ≤ n-W.card, ∀ T : Market j, T.states.card ≤ M j) :
    I.states.card ≤ I.weighted W.card M := by
  rw [hw.decomposition,weighted_eq]
  apply sum_le_sum
  intro P hp
  have he := hw.eligible_card (I.mem_prefixes.mp hp)
  rw [← he]
  apply bound
  rw [he]
  exact Nat.sub_le_sub_right (by simpa using card_le_univ (I.inactive (fun _ => W.card) P)) _

theorem Promotion.weighted_mono (h : I.Promotion J (fun _ => d)) (M : ℕ → ℕ) :
    I.weighted d M ≤ J.weighted d M := by
  apply sum_le_sum
  intro K _
  apply Nat.mul_le_mul_right
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => h.trials _ p)

theorem Initial.promoted_upper (hw : I.Initial W) (h : I.Promotion J (fun _ => W.card))
    (bound : ∀ j ≤ n-W.card, ∀ T : Market j, T.states.card ≤ M j) :
    I.states.card ≤ J.weighted W.card M :=
  le_trans (hw.weighted_upper bound) (h.weighted_mono _)

end StableMatching.Market
