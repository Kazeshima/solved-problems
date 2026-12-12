import Mathlib.Algebra.BigOperators.Ring.Finset
import StateMaximum.Tail

/-!
Weight transfer at a common next receiver. The input recurrence is
the first-winner decomposition, applied to each support. This file
checks the associated changes of summation and multiplicities.
-/

open Finset
open scoped Classical
noncomputable section

namespace EightRows

variable {α : Type} [DecidableEq α]

def winner (beats : α → α → Prop) (p : α) (A U : Finset α) :=
  p ∉ A ∧ (∀ r ∈ A, beats p r) ∧ insert p A ⊆ U

def oneReceiver (E : Finset α) (b : α) (beats : α → α → Prop)
    (q : Finset α → ℕ) (U : Finset α) :=
  1 + ∑ A ∈ (E.erase b).powerset, ∑ p ∈ E, if winner beats p A U then q A else 0

def newWeights (E : Finset α) (beats : α → α → Prop)
    (w : Finset α → ℕ) (A : Finset α) :=
  ∑ U ∈ E.powerset, ∑ p ∈ E, if winner beats p A U then w U else 0

theorem transfer_sum (E : Finset α) (b : α) (beats : α → α → Prop)
    (w q : Finset α → ℕ) :
    (∑ U ∈ E.powerset, w U * oneReceiver E b beats q U) =
      (∑ U ∈ E.powerset, w U) +
      ∑ A ∈ (E.erase b).powerset, newWeights E beats w A * q A := by
  simp_rw [oneReceiver,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,sum_comm (s := E.powerset) (t := (E.erase b).powerset)]
  congr 1
  apply sum_congr rfl
  intro A _
  unfold newWeights
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro p _
  split <;> simp

variable {E : Finset α} {b : α} {beats : α → α → Prop}

private theorem wins {A : Finset α} (ha : b ∉ A) (best : ∀ p ∈ A, beats b p)
    (U : Finset α) : winner beats b A U ↔ insert b A ⊆ U :=
  ⟨fun h => h.2.2,fun h => ⟨ha,best,h⟩⟩

theorem top_weight (w : Finset α → ℕ)
    (hb : b ∈ E) (best : ∀ a ∈ E.erase b, beats b a) :
    newWeights E beats w (E.erase b) = w E := by
  have term (U : Finset α) :
      (∑ p ∈ E, if winner beats p (E.erase b) U then w U else 0) =
      if E ⊆ U then w U else 0 := by
    rw [sum_eq_single_of_mem b hb]
    · simp only [wins (not_mem_erase _ _) best,insert_erase hb]
    · intro p hp hne
      exact if_neg (fun h => h.1 (mem_erase.mpr ⟨hne,hp⟩))
  unfold newWeights
  simp_rw [term]
  rw [sum_eq_single_of_mem E (mem_powerset.mpr (Subset.refl _))]
  · simp
  intro U hu hne
  exact if_neg (fun h => hne (Subset.antisymm (mem_powerset.mp hu) h))

private theorem sum_binomial (T : Finset α) (d : ℕ) :
    (d+1)^T.card = ∑ V ∈ T.powerset, d^V.card := by
  calc
    _ = ∏ _i ∈ T, (d+1) := by rw [prod_const]
    _ = _ := by
      rw [prod_add]
      simp

/-- It suffices to retain the summands in which b itself is the
first winner. This gives the next lower envelope with base d+1. -/
theorem transfer_weights (w : Finset α → ℕ) (d : ℕ)
    (hb : b ∈ E) (best : ∀ a ∈ E.erase b, beats b a)
    (weight : ∀ S ⊆ E, w E * d^(E.card-S.card) ≤ w S)
    (A : Finset α) (hA : A ⊆ E.erase b) :
    newWeights E beats w (E.erase b) * (d+1)^((E.erase b).card-A.card) ≤
      newWeights E beats w A := by
  let T := E.erase b \ A
  let g := fun U => ∑ p ∈ E, if winner beats p A U then w U else 0
  have sub : T ⊆ E := sdiff_subset.trans (erase_subset _ _)
  have size : (E.erase b).card - A.card = T.card := (card_sdiff hA).symm
  rw [top_weight w hb best,size,sum_binomial,mul_sum]
  calc
    _ ≤ ∑ V ∈ T.powerset, g (E \ V) := by
      apply sum_le_sum
      intro V hV
      have hv := mem_powerset.mp hV
      have hh := hv.trans sub
      have hc : E.card - (E \ V).card = V.card := by
        have := card_le_card hh
        rw [card_sdiff hh]
        omega
      have h := weight (E \ V) sdiff_subset
      rw [hc] at h
      apply le_trans h
      have good : winner beats b A (E \ V) := by
        refine ⟨fun h => (mem_erase.mp (hA h)).1 rfl,fun _ h => best _ (hA h),?_⟩
        intro p hp
        rcases mem_insert.mp hp with rfl | ha
        · exact mem_sdiff.mpr ⟨hb,fun h => (mem_erase.mp (mem_sdiff.mp (hv h)).1).1 rfl⟩
        exact mem_sdiff.mpr ⟨(mem_erase.mp (hA ha)).2,fun h => (mem_sdiff.mp (hv h)).2 ha⟩
      change w (E \ V) ≤ ∑ p ∈ E, if winner beats p A (E \ V) then w (E \ V) else 0
      have hl := single_le_sum (f := fun p => if winner beats p A (E \ V) then w (E \ V) else 0)
        (fun _ _ => Nat.zero_le _) hb
      simpa only [if_pos good] using hl
    _ = ∑ U ∈ T.powerset.image (fun V => E \ V), g U := by
      rw [sum_image]
      intro V hV Z hZ heq
      have inv : ∀ U ⊆ E, E \ (E \ U) = U := by
        intro U hU
        ext p
        rw [mem_sdiff,mem_sdiff]
        exact ⟨fun h => by_contra (fun hn => h.2 ⟨h.1,hn⟩),fun h => ⟨hU h,fun hh => hh.2 h⟩⟩
      have h := congrArg (fun U => E \ U) heq
      exact (inv _ ((mem_powerset.mp hV).trans sub)).symm.trans
        (h.trans (inv _ ((mem_powerset.mp hZ).trans sub)))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro U hu
      obtain ⟨V,_,rfl⟩ := mem_image.mp hu
      exact mem_powerset.mpr sdiff_subset

private theorem coatom_sum (w : Finset α → ℕ) {r : α} (hr : r ∈ E) :
    (∑ U ∈ E.powerset, if E.erase r ⊆ U then w U else 0) = w (E.erase r) + w E := by
  have hn : E.erase r ≠ E := fun h => not_mem_erase r E (h.symm ▸ hr)
  have he : E.powerset.filter (fun U => E.erase r ⊆ U) = {E.erase r,E} := by
    ext U
    rw [mem_filter,mem_powerset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hu,he⟩
      by_cases h : r ∈ U
      · right
        apply Subset.antisymm hu
        have := insert_subset h he
        rwa [insert_erase hr] at this
      left
      apply Subset.antisymm _ he
      intro p hp
      exact mem_erase.mpr ⟨fun hpr => h (hpr ▸ hp),hu hp⟩
    · rintro (rfl | rfl)
      · exact ⟨erase_subset _ _,Subset.refl _⟩
      exact ⟨Subset.refl _,erase_subset _ _⟩
  rw [← sum_filter,he,sum_insert (by simp [hn]),sum_singleton]

/-- At one missing row, the only possible first winners are the
overall favourite b and, if it is the runner-up, the missing row r. -/
theorem coatom_weight (w : Finset α → ℕ)
    (hb : b ∈ E) (best : ∀ a ∈ E.erase b, beats b a)
    {r : α} (hr : r ∈ E.erase b) :
    newWeights E beats w ((E.erase b).erase r) =
      w (E.erase r) + w E +
        if ∀ p ∈ (E.erase b).erase r, beats r p then w (E.erase b) + w E else 0 := by
  let A := (E.erase b).erase r
  have hbr := (mem_erase.mp hr).1.symm
  have hre := (mem_erase.mp hr).2
  have pair : ({b,r} : Finset α) ⊆ E := insert_subset hb (singleton_subset_iff.mpr hre)
  have hA : b ∉ A := fun h => not_mem_erase b E (mem_erase.mp h).2
  have hb' : ∀ p ∈ A, beats b p := fun p hp => best p (mem_erase.mp hp).2
  have hr' : r ∉ A := not_mem_erase _ _
  have ib : insert b A = E.erase r := by
    unfold A
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hbr,hb⟩)]
  have ir : insert r A = E.erase b := insert_erase hr
  unfold newWeights
  rw [sum_comm,← sum_subset pair]
  · rw [sum_insert (by simp [hbr]),sum_singleton]
    apply congrArg₂ (· + ·)
    · change (∑ U ∈ E.powerset, if winner beats b A U then w U else 0) = _
      simp only [wins hA hb',ib]
      exact coatom_sum w hre
    · change (∑ U ∈ E.powerset, if winner beats r A U then w U else 0) =
        if ∀ p ∈ A, beats r p then _ else _
      split
      · rename_i h
        simp only [wins hr' h,ir]
        exact coatom_sum w hb
      · rename_i h
        simp [winner,A] at h ⊢
        simp [h]
  · intro p hp hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    apply sum_eq_zero
    intro U _
    exact if_neg (fun hw => hw.1 (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hp⟩⟩))

end EightRows
