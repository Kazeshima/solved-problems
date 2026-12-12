import EightRows.Stability

/-!
Quantitative tail bounds for a disagreement on the next choice
among 5,4,3,2 rows respectively. The abstract weighted estimate
also applies after one or more recursive deletions.
-/

open Finset
open scoped Classical
open StateMaximum
noncomputable section

namespace EightRows

variable {α β : Type} [DecidableEq α]

def loss : ℕ → ℕ
  | 2 => 1
  | 3 => 12
  | 4 => 72
  | 5 => 187
  | _ => 0

theorem loss_formula {k : ℕ} (h : 2 ≤ k) (h' : k ≤ 5) :
    loss k + (if k = 5 then 29 else 0) = (k-1) * baseLoss k := by
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- A disagreement gives enough crossing pairs and triples to pay
every possible excess on the five-row set and leave a definite gap.
The two inputs on q are upper bounds for the restricted markets. -/
theorem weighted_loss (E : Finset α) (f : α → β) (w q : Finset α → ℕ)
    (lo : 2 ≤ E.card) (hi : E.card ≤ 5)
    (mixed : ∃ a ∈ E, ∃ b ∈ E, f a ≠ f b)
    (pos : 0 < w E)
    (weight : ∀ S ⊆ E, w E * (8-E.card)^(E.card-S.card) ≤ w S)
    (small : ∀ S ⊆ E, S.card ≤ 4 →
      q S + atMostThree (crossing E f) S ≤ bellTail S.card)
    (large : E.card = 5 → q E ≤ 232) :
    (∑ S ∈ E.powerset, w S * q S) + loss E.card ≤
      ∑ S ∈ E.powerset, w S * bellTail S.card := by
  let C := crossing E f
  have hc : C ⊆ powersetCard 2 E := filter_subset _ _
  have cm : E.card - 1 ≤ C.card := by
    obtain ⟨_,ha,_,hb,hab⟩ := mixed
    exact crossing_min f ha hb hab
  let extra := if E.card = 5 then 29 else 0
  have hn : loss E.card + w E * extra ≤ w E * (C.card * baseLoss E.card) := by
    calc
      _ ≤ w E * (loss E.card + extra) := by
        rw [mul_add]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _
      _ ≤ _ := by
        rw [show loss E.card + extra = _ from loss_formula lo hi]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cm)
  rw [← weighted_hits C hc,mul_sum] at hn
  apply Nat.le_of_add_le_add_right (b := w E * extra)
  rw [Nat.add_assoc]
  apply le_trans (Nat.add_le_add_left hn _)
  have he : w E * extra =
      ∑ S ∈ E.powerset, (if E = S then w E * extra else 0) := by simp
  rw [he,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  have sub := mem_powerset.mp hs
  by_cases k : S.card ≤ 4
  · have hq : q S + atMostThree C S ≤ bellTail S.card := small S sub k
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.mul_le_mul_left (w S) hq)
    rw [mul_add,← mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (weight S sub)) _
  · have ht := card_le_card sub
    have h5 : E.card = 5 := by omega
    have hse : S = E := eq_of_subset_of_card_le sub (by omega)
    subst S
    rw [if_pos rfl]
    have hq := Nat.mul_le_mul_left (w E) (large h5)
    simp only [atMostThree,h5,extra,↓reduceIte,show (5:ℕ) ≠ 2 by decide,show (5:ℕ) ≠ 3 by decide,or_self,mul_zero,
      add_zero,show bellTail 5 = 203 by rfl]
    omega

end EightRows

namespace StableMatching.Market
open EightRows

/-- Apply the five-row case to the actual prefix decomposition.
The assumptions on tail counts are precisely the small-market
bounds of the stability argument. -/
theorem Initial.disagreement_loss {I : Market 8} {W : Finset (Agent 8)}
    (hw : I.Initial W) (hd : W.card = 3)
    (f : Agent 8 → Agent 8)
    (mixed : ∃ a ∈ I.remainder W, ∃ b ∈ I.remainder W, f a ≠ f b)
    (small : ∀ S ⊆ I.remainder W, S.card ≤ 4 →
      I.tailCount W S + atMostThree (crossing (I.remainder W) f) S ≤ bellTail S.card)
    (large : I.tailCount W (I.remainder W) ≤ 232) :
    I.states.card + 187 ≤ I.weighted W.card bellTail := by
  let E := I.remainder W
  let w := fun S => (I.suffixClass W S).card
  have he : E.card = 5 := by simp [E,hw.remainder_card,hd]
  have pos : 0 < w E := card_pos.mpr ⟨I.completePrefix W,mem_filter.mpr
    ⟨I.mem_prefixes.mpr (I.complete_prefix_run W),rfl⟩⟩
  have weights : ∀ S ⊆ E, w E * (8-E.card)^(E.card-S.card) ≤ w S := by
    intro S hs
    have hm := I.suffix_multiplicity W E S hs
    rw [card_sdiff hs,hd,he] at hm
    rw [he]
    exact hm
  have h := weighted_loss E f w (I.tailCount W) (by omega) (by omega) mixed
    pos weights small (fun _ => large)
  rw [he] at h
  rw [hw.count_by_suffix,hw.weight_by_suffix]
  exact h

end StableMatching.Market
