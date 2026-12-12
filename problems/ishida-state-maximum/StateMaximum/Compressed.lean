import StateMaximum.Candidates
import StateMaximum.Clipping

/-!
A finite layer bound with free numerical parameters. The term
involving the large sets is an ordinary union bound. Choosing
K close to log₂ log n gives the upper half of Theorem 2 after
the elementary estimates in the paper.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n h K B g M : ℕ} (I : Market n)

def excessSets (h K : ℕ) (b : ℕ → ℕ) :=
  (range K).biUnion fun i => I.largeSets h (i+1) (b (i+1))

theorem excess_count (b u m : ℕ → ℕ)
    (hk : K ≤ h) (hg : g ≤ n) (hm : 0 < M) (hs : n ≤ M*h)
    (hr : ∀ i < K, M ≤ m (i+1) * 2^(5+(K-i)))
    (hb : ∀ i < K, 0 < b (i+1))
    (hu : ∀ i < K, u (i+1) + (∑ j ∈ range (i+1), (h+h) * m (j+1)) ≤ b (i+1))
    (hc : ∀ i < K, g ≤ u (i+1)) :
    (I.excessSets h K b).card ≤
      ∑ i ∈ range K, ((n * n.choose (i+1)) *
        ((n+1)*n.choose h * M^g * 2^(11*(g*2^K)))) / (u (i+1)).choose g := by
  refine le_trans card_biUnion_le ?_
  apply sum_le_sum
  intro i hi
  have hlt := mem_range.mp hi
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos (hc i hlt))).mpr
  exact I.large_bound m (by omega) (by omega) hg (hb i hlt) hm hs
    (fun j hj => hr j (by omega)) (hu i hlt)

theorem compressed_layer (b : ℕ → ℕ) (hk : K ≤ h)
    (hb : (∑ i ∈ range K, b (i+1)) ≤ B) :
    (h-K)^(n+B) * (I.occupancy h).card ≤
      n.choose h * ((h-K)^(n-h) * (h-K+1)^(n+B)) +
      (I.excessSets h K b).card * ((h-K)^(n+B) * (h+1)^(n-h)) := by
  let F := powersetCard h (univ : Finset (Agent n))
  let E := I.excessSets h K b
  let G := (h-K)^(n-h) * (h-K+1)^(n+B)
  let A := (h-K)^(n+B) * (h+1)^(n-h)
  rw [I.occupancy_formula,mul_sum]
  calc
    _ ≤ ∑ H ∈ F, (G + if H ∈ E then A else 0) := by
      apply sum_le_sum
      intro H hh
      have hc := (mem_powersetCard.mp hh).2
      split
      · have he := I.holders_upper H
        rw [I.holders_formula,hc] at he
        exact (Nat.mul_le_mul_left _ he).trans (Nat.le_add_left _ _)
      · rename_i hn
        rw [add_zero]
        apply I.clipped_grid hc hk
        refine le_trans (sum_le_sum ?_) hb
        intro i hi
        apply le_of_lt
        apply lt_of_not_ge
        intro h
        apply hn
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hh,h⟩⟩
    _ ≤ _ := by
      have hc : F.card = n.choose h := by simp [F,card_powersetCard]
      rw [sum_add_distrib,sum_const,hc,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (card_le_card (show F.filter (fun H => H ∈ E) ⊆ E from
          fun _ hp => (mem_filter.mp hp).2))) _

end StableMatching.Market
