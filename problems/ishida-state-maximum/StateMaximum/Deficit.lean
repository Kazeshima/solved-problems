import StateMaximum.Leading
import StateMaximum.Exceptional

/-!
Large sides of an unrestricted grid transfer to a single market
having the occupied receivers first in every row. There the sizes of
the terminal trial-count sets are increasing functions of the active
rows. This file also gives the deterministic deficit sum in Section 20.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {H S T W : Finset (Agent n)}
  {X : History n} {p : Agent n}

def deficit (H : Finset (Agent n)) : ℕ :=
  ∑ p ∈ univ \ H, (H.card - I.trials (insert p H) p)

/-- The set G_j of the paper at threshold r = h - j. This includes
both active and prospective rows. -/
def frontier (r : ℕ) (S : Finset (Agent n)) :=
  univ.filter (fun p => r < I.trials (insert p S) p)

@[simp] theorem mem_frontier {r : ℕ} :
    p ∈ I.frontier r S ↔ r < I.trials (insert p S) p := by simp [frontier]

theorem frontier_mono (r : ℕ) (hs : S ⊆ T) :
    I.frontier r S ⊆ I.frontier r T := by
  intro p hp
  exact (I.mem_frontier).mpr (lt_of_lt_of_le ((I.mem_frontier).mp hp)
    (pointers_mono (I.run_mono (insert_subset_insert p hs)) p))

def front (W : Finset (Agent n)) := I.defer Wᶜ

theorem front_initial (W : Finset (Agent n)) : (I.front W).Initial W := by
  simpa [front] using I.defer_initial Wᶜ

variable {I}

theorem Reach.front (hx : I.Reach X) (hw : X.image Prod.snd ⊆ W) :
    (I.front W).Reach X := by
  induction hx with
  | start => exact .start
  | @step X e _ hn hr ih =>
    rw [image_insert] at hw
    obtain ⟨he,hsub⟩ := insert_subset_iff.mp hw
    refine Reach.step (ih hsub) hn ?_
    intro f hf
    exact hr f ((I.defer_earlier Wᶜ (by simpa using he : e.2 ∉ Wᶜ)).mp hf).2

variable (I)

/-- Moving the occupied set to the front loses no free counter. -/
theorem front_trials (hw : W = (I.run H).image Prod.snd) (hp : p ∉ H) :
    I.trials (insert p H) p ≤ (I.front W).trials (insert p H) p := by
  let c := fun p => I.trials (insert p H) p - 1
  have hc : ∀ p, p ∉ H → c p < I.trials (insert p H) p :=
    fun p _ => Nat.sub_lt (I.trials_pos (mem_insert_self p H)) Nat.one_pos
  obtain ⟨X,hx,hh,hX⟩ := I.grid_exists hc
  have ha := hx.front (hx.occupied hh ▸ hw.ge : X.image Prod.snd ⊆ W)
  have he := ha.free_lt (show (I.front W).holders X = H from hh) hp
  rw [hX p hp] at he
  unfold c at he
  omega

theorem front_frontier (hw : W = (I.run H).image Prod.snd) (r : ℕ) :
    I.frontier r H \ H ⊆ (I.front W).frontier r H \ H := by
  intro p hp
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨(I.mem_frontier.mp hm).trans_le (I.front_trials hw hn)
    |> (I.front W).mem_frontier.mpr, hn⟩

private theorem threshold_sum (h q K : ℕ) :
    K ≤ h - q + ∑ j ∈ range K, (if h - (j+1) < q then 1 else 0 : ℕ) ∨ q = 0 := by
  by_cases hq : q = 0
  · exact Or.inr hq
  left
  induction K with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sum_range_succ]
    split <;> omega

theorem deficit_cumulative (H : Finset (Agent n)) (K : ℕ) :
    K * (n-H.card) ≤ I.deficit H +
      ∑ j ∈ range K, (I.frontier (H.card-(j+1)) H \ H).card := by
  let f := fun p j => if H.card - (j+1) < I.trials (insert p H) p then 1 else (0 : ℕ)
  have hsum : ∀ j, (∑ p ∈ univ \ H, f p j) = (I.frontier (H.card-(j+1)) H \ H).card := by
    intro j
    have he : (univ \ H).filter (fun p => H.card - (j+1) < I.trials (insert p H) p) =
        I.frontier (H.card-(j+1)) H \ H := by
      ext p
      simp [and_comm]
    unfold f
    rw [← sum_filter,he,sum_const]
    simp
  simp_rw [← hsum]
  rw [sum_comm (s := range K),deficit,← sum_add_distrib]
  calc
    _ = ∑ _p ∈ univ \ H, K := by
      rw [sum_const,card_sdiff (subset_univ _)]
      simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      exact (threshold_sum _ _ K).resolve_right (I.trials_pos (mem_insert_self p H)).ne'

end StableMatching.Market
