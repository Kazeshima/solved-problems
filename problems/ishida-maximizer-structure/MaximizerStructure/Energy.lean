import MaximizerStructure.Board
import MaximizerStructure.Coatom

/-!
The energy of a row of terminal ranks is at most seventeen.
Only a permutation of (3,2,2) can exceed fourteen.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market

theorem single_exception {α : Type*} [DecidableEq α] (S : Finset α)
    (F : α → ℕ) {a b : ℕ} (hab : a ≤ b) (hcap : ∀ i ∈ S, F i ≤ b)
    (hone : ∀ i ∈ S, ∀ j ∈ S, a < F i → a < F j → i = j) :
    (∑ i ∈ S, F i) ≤ (S.card-1)*a+b := by
  by_cases hx : ∃ i ∈ S, a < F i
  · obtain ⟨i,hi,hu⟩ := hx
    have hs : (∑ j ∈ S.erase i, F j) ≤ ∑ _ ∈ S.erase i, a := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      exact le_of_not_gt fun h => hji (hone j hj i hi h hu)
    rw [← sum_erase_add _ _ hi]
    apply Nat.add_le_add _ (hcap _ hi)
    simpa [card_erase_of_mem hi] using hs
  · have hs : (∑ i ∈ S, F i) ≤ ∑ _ ∈ S, a :=
      sum_le_sum fun i hi => le_of_not_gt fun h => hx ⟨i,hi,h⟩
    have hm : S.card ≤ S.card-1+1 := by omega
    have h := Nat.mul_le_mul_right a hm
    rw [Nat.add_mul,one_mul] at h
    simpa using hs.trans (show (∑ _ ∈ S, a) ≤ (S.card-1)*a+b by simpa using h.trans (Nat.add_le_add_left hab _))

variable (I : Market 4) {i j p q : Agent 4}

def energy (i : Agent 4) := ∑ p ∈ tri i, (I.cell i p)^2

def Rich (i : Agent 4) : Prop :=
  (∃ p ∈ tri i, I.cell i p = 3) ∧ ∀ p ∈ tri i, 2 ≤ I.cell i p

theorem row_cap (S : Finset (Agent 4)) (i : Agent 4) :
    (∑ p ∈ S, (I.cell i p)^2) ≤ (S.card-1)*4+9 := by
  refine single_exception S _ (by decide : 4 ≤ (9 : ℕ)) ?_ ?_
  · intro j _
    exact Nat.pow_le_pow_left (I.cell_max i j) 2
  · intro p _ q _ hp hq
    apply I.cell_unique (i := i)
    · have h := I.cell_max i p
      by_contra hn
      exact (not_le_of_gt hp) (Nat.pow_le_pow_left (by omega : I.cell i p ≤ 2) 2)
    · have h := I.cell_max i q
      by_contra hn
      exact (not_le_of_gt hq) (Nat.pow_le_pow_left (by omega : I.cell i q ≤ 2) 2)

theorem energy_max (i : Agent 4) : I.energy i ≤ 17 := by
  simpa [energy] using I.row_cap (tri i) i

theorem energy_weak (hi : ¬ I.Rich i) : I.energy i ≤ 14 := by
  by_cases hx : ∃ p ∈ tri i, I.cell i p = 3
  · have hn : ¬ ∀ p ∈ tri i, 2 ≤ I.cell i p := fun h => hi ⟨hx,h⟩
    push_neg at hn
    obtain ⟨p,hp,h⟩ := hn
    have hu := I.row_cap ((tri i).erase p) i
    rw [card_erase_of_mem hp,card_tri] at hu
    have hh := Nat.pow_le_pow_left (show I.cell i p ≤ 1 by omega) 2
    rw [energy,← add_sum_erase _ _ hp]
    omega
  · have hu : I.energy i ≤ ∑ _ ∈ tri i, 4 := by
      apply sum_le_sum
      intro p hp
      have := I.cell_max i p
      have hn : I.cell i p ≠ 3 := fun h => hx ⟨_,hp,h⟩
      exact Nat.pow_le_pow_left (by omega : I.cell i p ≤ 2) 2
    simpa using hu.trans (show (∑ _ ∈ tri i, 4) ≤ 14 by simp)

theorem energy_univ (i : Agent 4) : (∑ j, (I.cell i j)^2) = I.energy i := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp [energy,tri]

theorem squares (x y : ℕ) : 2 * (x*y) ≤ x^2+y^2 := by
  rcases le_total x y with h | h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem strict_squares {x y : ℕ} (hne : x ≠ y) : 2 * (x*y) < x^2+y^2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z,he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [he]
    nlinarith
  · obtain ⟨z,he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [he]
    nlinarith

theorem energy_bound : 2 * (I.occupancy 2).card ≤ ∑ i, I.energy i := by
  simp_rw [← I.energy_univ]
  exact I.price _ (fun _ _ => squares _ _)

theorem energy_strict (hne : I.cell i j ≠ I.cell j i) :
    2 * (I.occupancy 2).card < ∑ i, I.energy i := by
  have hh : 2 * (∑ i, ∑ j, I.cell i j * I.cell j i) <
      ∑ i, ∑ j, ((I.cell i j)^2 + (I.cell j i)^2) := by
    simp only [mul_sum]
    refine sum_lt_sum (fun _ _ => sum_le_sum fun _ _ => squares _ _) ?_
    exact ⟨i,mem_univ _,sum_lt_sum (fun _ _ => squares _ _) ⟨j,mem_univ _,strict_squares hne⟩⟩
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => (I.cell j i)^2),← I.board] at hh
  simp_rw [I.energy_univ] at hh
  omega

end StableMatching.Market
