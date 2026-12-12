import StateMaximum.HigherBound

/-!
The extension of the exceptional-row injection to variable products.
Each product at occupancy h can be replaced by ordinary clipped trials
over a larger set of rows. The new index itself records the exceptional
rows used in the expansion.
-/

open Finset
open scoped Classical
noncomputable section

namespace EightRows

theorem weighted_injection {α β : Type*} (a : Finset α) (b : Finset β)
    (f : α → β) (g : α → ℕ) (u : β → ℕ)
    (hm : ∀ i ∈ a, f i ∈ b)
    (hi : ∀ i ∈ a, ∀ j ∈ a, f i = f j → i = j)
    (hle : ∀ i ∈ a, g i ≤ u (f i)) :
    ∑ i ∈ a, g i ≤ ∑ j ∈ b, u j := by
  calc
    _ ≤ ∑ i ∈ a, u (f i) := sum_le_sum hle
    _ = ∑ j ∈ a.image f, u j := (sum_image hi).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hm _ hi

theorem diff_combine {α : Type*} [Fintype α] [DecidableEq α] (K U : Finset α) :
    (univ \ K) \ U = univ \ (K ∪ U) := by
  ext i
  simp [not_or]

theorem remove_right {α : Type*} [DecidableEq α] {K U : Finset α}
    (hu : Disjoint K U) : (K ∪ U) \ U = K := by
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun hi => ⟨Or.inl hi,disjoint_left.mp hu hi⟩⟩

end EightRows

namespace StableMatching.Market
open EightRows
variable {n h : ℕ} (I : Market n) {H T K L : Finset (Agent n)}

def upperSets (n h : ℕ) : Finset (Finset (Agent n)) := univ.filter (fun K => h ≤ K.card)

@[simp] theorem mem_upperSets : K ∈ upperSets n h ↔ h ≤ K.card := by
  simp [upperSets]

def cappedRank (h : ℕ) (K : Finset (Agent n)) (p : Agent n) :=
  min h (I.trials K p)

theorem cappedRank_mono (h : ℕ) (sub : K ⊆ L) (p : Agent n) :
    I.cappedRank h K p ≤ I.cappedRank h L p :=
  min_le_min le_rfl (pointers_mono (I.run_mono sub) p)

private theorem full_expansion (hh : H.card = h) :
    (∏ p ∈ univ \ H, I.trials (insert p H) p) =
      ∑ T ∈ (I.exceptional H).powerset,
        ∏ p ∈ univ \ (H ∪ T), I.cappedRank h (insert p H) p := by
  let d : Agent n → ℕ := fun p => if p ∈ I.exceptional H then 1 else 0
  let b := fun p => I.cappedRank h (insert p H) p
  let g := fun T => (∏ p ∈ T, d p) * ∏ p ∈ (univ \ H) \ T, b p
  have hex : I.exceptional H ⊆ univ \ H := filter_subset _ _
  calc
    _ = ∏ p ∈ univ \ H, (d p + b p) := by
      apply prod_congr rfl
      intro p hp
      have hle := I.trials_le (insert p H) p
      rw [card_insert_of_not_mem (mem_sdiff.mp hp).2,hh] at hle
      by_cases he : I.trials (insert p H) p = h + 1
      · have hm : p ∈ I.exceptional H := mem_filter.mpr ⟨hp,by rwa [hh]⟩
        simp [d,b,cappedRank,hm,he,Nat.add_comm]
      · have hm : p ∉ I.exceptional H :=
          fun hv => he ((mem_filter.mp hv).2.trans (by rw [hh]))
        have hl : I.trials (insert p H) p ≤ h := by omega
        simp [d,b,cappedRank,hm,min_eq_right hl]
    _ = ∑ T ∈ (univ \ H).powerset, g T := prod_add d b _
    _ = ∑ T ∈ (I.exceptional H).powerset, g T := by
      symm
      refine sum_subset (fun T ht => mem_powerset.mpr ((mem_powerset.mp ht).trans hex)) ?_
      intro T _ ht
      obtain ⟨p,hp⟩ := sdiff_nonempty.mpr (mt mem_powerset.mpr ht)
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      have h0 : ∏ p ∈ T, d p = 0 := prod_eq_zero hp (by simp [d,hn])
      simp [g,h0]
    _ = _ := by
      apply sum_congr rfl
      intro T ht
      have h1 : ∏ p ∈ T, d p = 1 :=
        prod_eq_one fun p hp => if_pos (mem_powerset.mp ht hp)
      simp [g,h1,diff_combine,b]

private theorem recover_set {G X Y : Finset (Agent n)}
    (hk : K.card = h) (hl : L.card = h)
    (hK : K ⊆ G) (hL : L ⊆ G)
    (hx : ∃ A, I.Record G K A) (hy : ∃ B, I.Record G L B)
    (hX : G \ K = X) (hY : G \ L = Y) : K = L ∧ X = Y := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  have he : K = L := by
    rcases (card_le_card hK).eq_or_lt with hc | hc
    · exact (eq_of_subset_of_card_le hK hc.ge).trans
        (eq_of_subset_of_card_le hL (by omega)).symm
    · exact hA.holders_unique hB (hk.trans hl.symm)
        (sdiff_nonempty.mpr (fun sub => by have := card_le_card sub; omega))
        (sdiff_nonempty.mpr (fun sub => by have := card_le_card sub; omega))
  subst L
  exact ⟨rfl,hX.symm.trans hY⟩

def shortRanks (h : ℕ) (S : Finset (Agent n)) (v : Agent n → ℕ) :=
  S.filter (fun p => v p ≤ h)

def usable (h : ℕ) :=
  (upperSets n h).filter (fun K => (shortRanks h K (I.trials K)).card ≤ h)

/-- Eliminate all factors of size h+1. Each row recorded as such a
factor still has at least h+1 trials in the enlarged restriction. -/
theorem clipped_usable (h : ℕ) :
    (I.occupancy h).card ≤
    ∑ K ∈ I.usable h, ∏ p ∈ univ \ K, I.cappedRank h (insert p K) p := by
  let R := (powersetCard h univ).sigma fun H => (I.exceptional H).powerset
  let union : (Σ _ : Finset (Agent n), Finset (Agent n)) → Finset (Agent n) :=
    fun a => a.1 ∪ a.2
  have hr : ∀ a ∈ R, a.1.card = h ∧ a.1 ⊆ union a ∧ union a \ a.1 = a.2 ∧
      ∃ Y, I.Record (union a) a.1 Y := by
    intro a ha
    obtain ⟨hh,ht⟩ := mem_sigma.mp ha
    have hs := mem_powerset.mp ht
    refine ⟨(mem_powersetCard.mp hh).2,subset_union_left,?_,I.record_exists hs⟩
    rw [show union a = a.2 ∪ a.1 from union_comm _ _]
    exact remove_right (disjoint_left.mpr fun p hp => (mem_sdiff.mp (mem_filter.mp (hs hp)).1).2)
  rw [I.occupancy_formula]
  calc
    _ = ∑ H ∈ powersetCard h univ, ∑ T ∈ (I.exceptional H).powerset,
        ∏ p ∈ univ \ (H ∪ T), I.cappedRank h (insert p H) p :=
      sum_congr rfl fun H hh => I.full_expansion (mem_powersetCard.mp hh).2
    _ ≤ _ := by
      rw [sum_sigma']
      refine weighted_injection R _ union _ _ ?_ ?_ ?_
      · intro a ha
        obtain ⟨hh,hs,_⟩ := hr a ha
        have hm : shortRanks h (union a) (I.trials (union a)) ⊆ a.1 := by
          intro p hp
          obtain ⟨hit,hp⟩ := mem_filter.mp hp
          rcases mem_union.mp hit with hc | ht
          · exact hc
          · have hs' : insert p a.1 ⊆ union a := insert_subset hit hs
            have he := (mem_filter.mp (mem_powerset.mp (mem_sigma.mp ha).2 ht)).2
            have hlo := pointers_mono (I.run_mono hs') p
            change I.trials (insert p a.1) p ≤ I.trials (union a) p at hlo
            omega
        exact mem_filter.mpr ⟨mem_upperSets.mpr (hh ▸ card_le_card hs),
          (card_le_card hm).trans hh.le⟩
      · intro a ha b hb he
        obtain ⟨hk,hs,hx,hX⟩ := hr a ha
        obtain ⟨hl,ht,hy,hY⟩ := hr b hb
        rw [← he] at ht hy hY
        obtain ⟨h1,h2⟩ := I.recover_set hk hl hs ht hX hY hx hy
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro a ha
        exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ =>
          I.cappedRank_mono h (insert_subset_insert _ (hr a ha).2.1) p

/-- A simpler consequence used by the uniform upper bound. -/
theorem clipped_occupancy (h : ℕ) :
    (I.occupancy h).card ≤
    ∑ K ∈ upperSets n h, ∏ p ∈ univ \ K, I.cappedRank h (insert p K) p :=
  le_trans (I.clipped_usable h)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

end StableMatching.Market
