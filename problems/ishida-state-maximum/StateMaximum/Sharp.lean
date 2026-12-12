import StateMaximum.Fibers
import StateMaximum.Scaling

/-!
The finite exception estimate of Sections 16–20. We round n/h up
to an integer M and use an extra bit per insertion. For each
restriction size we bound the number of possible root sets by all
subsets of the overflow rows. This costs a further bit per insertion.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open StateMaximum
variable {n k g b K M u : ℕ} {I : Market n} {W : Finset (Agent n)}

theorem Initial.record_upper (hw : I.Initial W) (hk : k ≤ K) (hn : k ≤ W.card)
    (hs : n ≤ M*W.card) :
    (∑ e ∈ I.records W.card k b g, recordWeight M e) ≤
      (n+1)*(n.choose W.card * M^n) * 2^(4*(g*2^K)) := by
  let R := I.records W.card k b g
  have hm : ∀ e ∈ R, enlarged e ∈ (univ : Finset (Agent n)).powerset :=
    fun e _ => mem_powerset.mpr (subset_univ _)
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (weighted_layers (α := Agent n) (by simp) hs))
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  let F := I.column W.card k b g S
  by_cases hf : F.Nonempty
  · obtain ⟨e,he⟩ := hf
    have hle : W.card ≤ S.card := by
      rw [(I.column_size he).1]
      omega
    rw [if_pos hle]
    calc
      _ = ∑ _e ∈ F, M^(n-(S.card-W.card)) := by
        apply sum_congr rfl
        intro f hh
        rw [recordWeight,(I.column_size hh).1,Nat.add_sub_cancel_left]
      _ = M^(n-(S.card-W.card)) * F.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (hw.column_count hk hn)
  · change (∑ e ∈ F, recordWeight M e) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hf,sum_empty]
    exact Nat.zero_le _

/-- Uniform in the preferences. The bound is stated before choosing the
cutoffs and uses natural numbers only. The parameter b is the minimum
number of outside rows required to reach position |W|-k+1. -/
theorem Initial.large_bound (hw : I.Initial W) (m : ℕ → ℕ)
    (hk : k ≤ K) (hn : k ≤ W.card) (hg : g ≤ n)
    (hm : 0 < M) (hs : n ≤ M*W.card)
    (hr : ∀ i < k, M ≤ m (i+1) * 2^(5+(K-i)))
    (hu : u + (∑ i ∈ range k, (W.card + W.card) * m (i+1)) ≤ b) :
    (I.largeSets W.card k b).card * u.choose g ≤
      (n+1)*n.choose W.card * M^g * 2^(11*(g*2^K)) := by
  let D := g*2^K
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^(n-g) from Nat.pow_pos hm)
  refine le_trans (hw.record_lower m hk hn hm hr hu) ?_
  refine le_trans (Nat.mul_le_mul_right _ (hw.record_upper (b := b) (g := g) hk hn hs)) ?_
  rw [show 11*(g*2^K) = 4*D+7*D by unfold D; omega,pow_add,
    show M^n = M^g * M^(n-g) by rw [← pow_add,Nat.add_sub_of_le hg]]
  unfold D
  exact le_of_eq (by ac_rfl)

end StableMatching.Market
