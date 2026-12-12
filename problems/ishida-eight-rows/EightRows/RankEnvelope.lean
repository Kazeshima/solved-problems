import EightRows.RankExpansion
import EightRows.RankAM

/-!
A correlated estimate for one occupancy. Use the arithmetic-geometric
mean only on the part with coefficient one. This keeps the upper
weight and trial moment in the same restriction, so the two cannot
be maximized at incompatible rank profiles.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open EightRows
variable {n h b L : ℕ} (I : Market n)

theorem rank_incidence (h : ℕ) (g : Finset (Agent n) → Agent n → ℕ) :
    (∑ K ∈ upperSets n h, ∑ p ∈ univ \ K, g (insert p K) p) =
      ∑ S ∈ upperSets n (h+1), ∑ p ∈ S, g S p := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
    (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hk,hp⟩ := mem_sigma.mp ha
    have hc := mem_upperSets.mp hk
    refine mem_sigma.mpr ⟨mem_upperSets.mpr ?_,mem_insert_self _ _⟩
    rw [card_insert_of_not_mem (mem_sdiff.mp hp).2]
    omega
  · intro a ha
    obtain ⟨hk,hp⟩ := mem_sigma.mp ha
    have hc := mem_upperSets.mp hk
    refine mem_sigma.mpr ⟨mem_upperSets.mpr ?_,mem_sdiff.mpr ⟨mem_univ _,by simp⟩⟩
    rw [card_erase_of_mem hp]
    omega
  · intro a ha
    exact Sigma.ext (erase_insert (mem_sdiff.mp (mem_sigma.mp ha).2).2) (heq_of_eq rfl)
  · intro a ha
    exact Sigma.ext (insert_erase (mem_sigma.mp ha).2) (heq_of_eq rfl)
  · intro a _
    rfl

def profileWeight (h b : ℕ) (S : Finset (Agent n)) (x : Agent n → ℕ) :=
  ∑ U ∈ qualified h S x, ∏ p ∈ U, (min h (x p) - b)

def profileMoment (h b L : ℕ) (S : Finset (Agent n)) (x : Agent n → ℕ) :=
  ∑ p ∈ S, L/(n+1-S.card) * (min b (min h (x p)))^(n+1-S.card)

def profileScore (h b L : ℕ) (S : Finset (Agent n)) (x : Agent n → ℕ) :=
  L * ((profileWeight h b S x - 1) * b^(n-S.card)) + profileMoment h b L S x

private theorem scaled_product (S : Finset (Agent n)) (f : Agent n → ℕ)
    (hu : ∀ i, i ∈ univ \ S → f i ≤ b) (A : ℕ)
    (hd : (univ \ S).Nonempty → (univ \ S).card ∣ L) :
    L * (A * ∏ p ∈ univ \ S, f p) ≤
      L * ((A-1)*b^(n-S.card)) + ((if S = univ then L else 0) +
      ∑ p ∈ univ \ S, (L/(n-S.card)) * (f p)^(n-S.card)) := by
  have hc : (univ \ S).card = n-S.card := by
    rw [card_sdiff (subset_univ _)]
    simp
  have hx : (∏ p ∈ univ \ S, f p) ≤ b^(n-S.card) := by
    calc
      _ ≤ ∏ _p ∈ univ \ S, b := prod_le_prod (fun _ _ => Nat.zero_le _) hu
      _ = _ := by rw [prod_const,hc]
  have hm : L * ∏ p ∈ univ \ S, f p ≤ (if S = univ then L else 0) +
      ∑ p ∈ univ \ S, (L/(n-S.card)) * (f p)^(n-S.card) := by
    by_cases hz : S = univ
    · simp [hz]
    have hn : (univ \ S).Nonempty :=
      sdiff_nonempty.mpr fun hs => hz (Subset.antisymm (subset_univ _) hs)
    have h := Nat.mul_le_mul_left (L/(univ \ S).card) (nat_mean (univ \ S) f)
    rw [← mul_assoc,Nat.div_mul_cancel (hd hn),mul_sum,hc] at h
    simpa only [if_neg hz,zero_add] using h
  calc
    _ ≤ L * (((A-1)+1) * ∏ p ∈ univ \ S, f p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := by
      rw [add_mul,one_mul,mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)) hm

/-- For any common multiple of the outside set sizes, one can bound
the whole occupancy by a sum of scores on individual restrictions. -/
theorem rank_envelope (h b : ℕ) (hd : ∀ t, 0 < t → t ≤ n-h → t ∣ L) :
    L * (I.occupancy h).card ≤
      L + ∑ S ∈ upperSets n (h+1), profileScore h b L S (I.trials S) := by
  let g := fun S p => (L/(n+1-S.card)) * (I.baseRank h b S p)^(n+1-S.card)
  let e := fun S => L * ((I.rankWeight h b S - 1) * b^(n-S.card))
  have hs : upperSets n (h+1) ⊆ upperSets n h := fun _ hS =>
    mem_upperSets.mpr (le_trans (Nat.le_succ h) (mem_upperSets.mp hS))
  have he : (∑ S ∈ upperSets n h, e S) = ∑ S ∈ upperSets n (h+1), e S := by
    symm
    apply sum_subset hs
    intro S ha hb
    have hc : S.card = h := by
      have := mem_upperSets.mp ha
      have : ¬ h+1 ≤ S.card := mt mem_upperSets.mpr hb
      omega
    simp [e, I.rankWeight_exact hc]
  have hone : (∑ S ∈ upperSets n h, if S = univ then L else 0) ≤ L := by
    rw [sum_ite_eq']
    split <;> omega
  calc
    _ ≤ L * ∑ S ∈ upperSets n h, I.rankWeight h b S *
         ∏ p ∈ univ \ S, I.baseRank h b (insert p S) p :=
           Nat.mul_le_mul_left L (I.rank_expansion h b)
    _ ≤ ∑ S ∈ upperSets n h, (e S + ((if S = univ then L else 0) +
         ∑ p ∈ univ \ S, g (insert p S) p)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro S ha
      have hd' : (univ \ S).Nonempty → (univ \ S).card ∣ L := by
        intro hn
        apply hd _ (card_pos.mpr hn)
        rw [card_sdiff (subset_univ _)]
        have hh := mem_upperSets.mp ha
        simpa using Nat.sub_le_sub_left hh n
      refine le_trans (scaled_product S (fun p => I.baseRank h b (insert p S) p)
          (b:=b) (fun _ _ => min_le_left _ _) (I.rankWeight h b S) hd') ?_
      apply Nat.add_le_add_left
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro p hp
      unfold g
      rw [card_insert_of_not_mem (mem_sdiff.mp hp).2, Nat.add_sub_add_right]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,he,rank_incidence,add_left_comm]
      refine Nat.add_le_add hone ?_
      rw [← sum_add_distrib]
      exact le_rfl

theorem rank_envelope_eight (J : Market 8) (hh : 4 ≤ h) (b : ℕ) :
    12 * (J.occupancy h).card ≤
      12 + ∑ S ∈ upperSets 8 (h+1), profileScore h b 12 S (J.trials S) := by
  apply J.rank_envelope
  intro t ht ht'
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

end StableMatching.Market
