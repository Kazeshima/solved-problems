import StateMaximum.Sampling

/-!
Each unseen receiver has conditional probability at least 1/h.
This gives a lower estimate for a sample against a nonnegative test
function supported on the unseen receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [Fintype α] (Ω : Finset β) (J : β → ℕ → α)

def unseen (j : ℕ → α) (t : ℕ) :=
  univ.filter (fun r => ∀ s < t, j s ≠ r)

def missing (j : ℕ → α) (t : ℕ) := (unseen j t).card

def Lower (h t : ℕ) : Prop :=
  ∀ S ⊆ Ω, Known Ω J t S → ∀ r, (∀ u ∈ S, r ∈ unseen (J u) t) →
    S.card ≤ h * (S.filter (fun u => J u t = r)).card

variable {Ω J} {D h t : ℕ}

theorem Lower.weight (hs : Lower Ω J h t) (r : α)
    (f : β → ℕ) (hp : ∀ u, f u ≠ 0 → r ∈ unseen (J u) t) (hf : Adapted J t f) :
    (∑ u ∈ Ω, f u) ≤ h * (∑ u ∈ Ω, if J u t = r then f u else 0) := by
  have hm : ∀ u ∈ Ω, f u ∈ Ω.image f := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm f,← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro w _
  let S := Ω.filter (fun u => f u = w)
  have hk : Known Ω J t S := by
    intro u hu v hv he
    exact mem_filter.mpr ⟨hv,(hf u v he).symm.trans (mem_filter.mp hu).2⟩
  let T := S.filter (fun u => J u t = r)
  rw [← sum_filter]
  have h1 : (∑ u ∈ T, f u) = T.card * w := by
    refine (sum_congr rfl (g := fun _ => w) ?_).trans (by simp)
    exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  have h2 : (∑ u ∈ S, f u) = S.card * w := by
    refine (sum_congr rfl (g := fun _ => w) ?_).trans (by simp)
    exact fun _ h => (mem_filter.mp h).2
  rw [h1,h2,← mul_assoc]
  by_cases hw : w = 0
  · simp [hw]
  exact Nat.mul_le_mul_right w (hs S (filter_subset _ _) hk r
    (fun u hu => hp u ((mem_filter.mp hu).2 ▸ hw)))

theorem Lower.draw_nat (hs : Lower Ω J h t) (f : β → α → ℕ)
    (hp : ∀ u r, f u r ≠ 0 → r ∈ unseen (J u) t) (hf : Adapted J t f) :
    (∑ u ∈ Ω, ∑ r, f u r) ≤ h * (∑ u ∈ Ω, f u (J u t)) := by
  have he : (∑ u ∈ Ω, f u (J u t)) =
      ∑ r, ∑ u ∈ Ω, if J u t = r then f u r else 0 := by
    rw [sum_comm (s := univ)]
    simp
  rw [he,mul_sum,sum_comm (s := Ω)]
  apply sum_le_sum
  intro r _
  exact hs.weight r (fun u => f u r) (fun u => hp u r)
    (fun u v h => congrFun (hf u v h) r)

theorem unseen_agree {j j' : ℕ → α} (he : ∀ s < t, j s = j' s) :
    unseen j t = unseen j' t := by
  ext r
  simp only [unseen,mem_filter,mem_univ,true_and]
  exact ⟨fun h s hs => (he s hs) ▸ h s hs,fun h s hs => (he s hs).symm ▸ h s hs⟩

theorem unseen_next (j : ℕ → α) (t : ℕ) :
    unseen j (t+1) = (unseen j t).erase (j t) := by
  ext r
  simp only [unseen,mem_filter,mem_erase,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨Ne.symm (h _ (Nat.lt_succ_self _)),fun s hs => h s (by omega)⟩
  · rintro ⟨h,hh⟩ s hs
    rcases (Nat.le_of_lt_succ hs).lt_or_eq with he | rfl
    · exact hh s he
    · exact Ne.symm h

def unseenWeight (j : ℕ → α) (t : ℕ) (k : ℕ) (r : α) : ℕ :=
  if r ∈ unseen j t then k else 0

theorem unseen_total (j : ℕ → α) (t k : ℕ) :
    (∑ r, unseenWeight j t k r) = missing j t * k := by
  simp [unseenWeight,← sum_filter,missing]

theorem missing_step (j : ℕ → α) (t : ℕ) :
    missing j (t+1) + unseenWeight j t 1 (j t) = missing j t := by
  unfold missing unseenWeight
  rw [unseen_next]
  split
  · rename_i h
    rw [card_erase_of_mem h,Nat.sub_add_cancel (card_pos.mpr ⟨_,h⟩)]
  · rename_i h
    rw [erase_eq_of_not_mem h,add_zero]

def ordered (j : ℕ → α) (t : ℕ) := missing j t * (missing j t - 1)

theorem ordered_step (j : ℕ → α) (t : ℕ) :
    ordered j (t+1) + 2 * unseenWeight j t (missing j t - 1) (j t) = ordered j t := by
  have hm := missing_step j t
  unfold ordered
  unfold unseenWeight at *
  split at hm
  · rename_i h
    rw [if_pos h,← hm]
    generalize missing j (t+1) = a
    cases a with
    | zero => decide
    | succ a =>
      simp only [Nat.succ_sub_one]
      ring
  · rename_i h
    rw [if_neg h,← hm]
    simp

end StateMaximum.Allocation
