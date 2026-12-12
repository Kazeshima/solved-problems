import EightRows.RankClip

/-!
Split each clipped trial into the part at most b and the excess.
Every term of degree j in the excess moves to the restriction enlarged
by those j rows. The new coefficient is a truncated sum of elementary
symmetric sums in the excesses of actual terminal ranks. Discard
terms in which more than h short rows would remain outside U.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open EightRows
variable {n h b : ℕ} (I : Market n) {K U : Finset (Agent n)}

def smallSets (h : ℕ) (S : Finset (Agent n)) :=
  S.powerset.filter fun U => h + U.card ≤ S.card

def qualified (h : ℕ) (S : Finset (Agent n)) (v : Agent n → ℕ) :=
  (smallSets h S).filter fun U => (shortRanks h (S \ U) v).card ≤ h

def baseRank (h b : ℕ) (K : Finset (Agent n)) (p : Agent n) :=
  min b (I.cappedRank h K p)

def excessRank (h b : ℕ) (K : Finset (Agent n)) (p : Agent n) :=
  I.cappedRank h K p - b

def rankWeight (h b : ℕ) (S : Finset (Agent n)) :=
  ∑ U ∈ qualified h S (I.trials S), ∏ p ∈ U, I.excessRank h b S p

private theorem product_split (h b : ℕ) (K : Finset (Agent n)) :
    (∏ p ∈ univ \ K, I.cappedRank h (insert p K) p) =
      ∑ U ∈ (univ \ K).powerset,
        (∏ p ∈ U, I.excessRank h b (insert p K) p) *
          ∏ p ∈ univ \ (K ∪ U), I.baseRank h b (insert p K) p := by
  let f := fun p => I.excessRank h b (insert p K) p
  let g := fun p => I.baseRank h b (insert p K) p
  calc
    _ = ∏ p ∈ univ \ K, (f p + g p) := by
      apply prod_congr rfl
      intro i _
      unfold f g excessRank baseRank
      omega
    _ = _ := by
      rw [prod_add]
      exact sum_congr rfl fun U _ => by rw [diff_combine]

private theorem enlarged_term (h b : ℕ) (K U : Finset (Agent n)) :
    (∏ p ∈ U, I.excessRank h b (insert p K) p) *
      (∏ p ∈ univ \ (K ∪ U), I.baseRank h b (insert p K) p) ≤
    (∏ p ∈ U, I.excessRank h b (K ∪ U) p) *
      (∏ p ∈ univ \ (K ∪ U), I.baseRank h b (insert p (K ∪ U)) p) := by
  apply Nat.mul_le_mul
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hs : insert p K ⊆ K ∪ U :=
      insert_subset (mem_union_right _ hp) subset_union_left
    exact Nat.sub_le_sub_right (I.cappedRank_mono h hs p) b
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p _
    exact min_le_min le_rfl (I.cappedRank_mono h (insert_subset_insert _ subset_union_left) p)

/-- A rank-sensitive upper bound for a single occupancy, for every baseline b. -/
theorem rank_expansion (h b : ℕ) :
    (I.occupancy h).card ≤
      ∑ S ∈ upperSets n h, I.rankWeight h b S *
        ∏ p ∈ univ \ S, I.baseRank h b (insert p S) p := by
  let R := (I.usable h).sigma fun K => (univ \ K).powerset
  let tgt := (upperSets n h).sigma (fun S => qualified h S (I.trials S))
  let f : (Σ _ : Finset (Agent n), Finset (Agent n)) →
      (Σ _ : Finset (Agent n), Finset (Agent n)) := fun a => ⟨a.1 ∪ a.2, a.2⟩
  have hd : ∀ a ∈ R, Disjoint a.1 a.2 := by
    intro a ha
    exact disjoint_sdiff.mono_right (mem_powerset.mp (mem_sigma.mp ha).2)
  calc
    _ ≤ _ := I.clipped_usable h
    _ = ∑ K ∈ I.usable h, ∑ U ∈ (univ \ K).powerset,
        (∏ p ∈ U, I.excessRank h b (insert p K) p) *
          ∏ p ∈ univ \ (K ∪ U), I.baseRank h b (insert p K) p :=
      sum_congr rfl fun K _ => I.product_split h b K
    _ ≤ _ := by
      unfold rankWeight
      simp only [sum_mul]
      rw [sum_sigma',sum_sigma' (upperSets n h) (fun S => qualified h S (I.trials S))]
      refine weighted_injection R tgt f _ _ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hu,hu'⟩ := mem_filter.mp (mem_sigma.mp ha).1
        have h1 := mem_upperSets.mp hu
        have h2 := card_union_of_disjoint (hd a ha)
        refine mem_sigma.mpr ⟨mem_upperSets.mpr ?_, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,?_⟩,?_⟩⟩
        · exact le_trans h1 (card_le_card subset_union_left)
        · exact le_trans (Nat.add_le_add_right h1 _) h2.ge
        · rw [remove_right (hd a ha)]
          refine le_trans (card_le_card ?_) hu'
          intro p hp
          obtain ⟨hm,hc⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hm,le_trans (pointers_mono
            (I.run_mono subset_union_left) p) hc⟩
      · intro a ha c hc he
        have h1 : a.1 ∪ a.2 = c.1 ∪ c.2 := congrArg Sigma.fst he
        have h2 : a.2 = c.2 := congrArg (fun x => x.2) he
        have heq : a.1 = c.1 := by
          calc
            _ = (a.1 ∪ a.2) \ a.2 := (remove_right (hd a ha)).symm
            _ = (c.1 ∪ c.2) \ c.2 := by rw [h1,h2]
            _ = _ := remove_right (hd c hc)
        exact Sigma.ext heq (heq_of_eq h2)
      · intro a _
        exact I.enlarged_term h b a.1 a.2

theorem rankWeight_exact {S : Finset (Agent n)} (hs : S.card = h) :
    I.rankWeight h b S = 1 := by
  unfold rankWeight
  rw [sum_eq_single ∅]
  · simp
  · intro U hu hne
    obtain ⟨_,hsize⟩ := mem_filter.mp (mem_filter.mp hu).1
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    omega
  · intro hn
    have hc : (shortRanks h (S \ ∅) (I.trials S)).card ≤ h := by
      rw [sdiff_empty]
      exact (card_filter_le _ _).trans hs.le
    exact False.elim (hn (mem_filter.mpr ⟨by simp [smallSets,hs],hc⟩))

end StableMatching.Market
