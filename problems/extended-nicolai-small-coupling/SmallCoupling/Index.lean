import SmallCoupling.Transfer
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! The two parities of independent occupation strings have unequal sizes. -/

namespace SmallCoupling
namespace Cycle

variable {n : ℕ}

def indep (s : Finset (ZMod n)) : Prop := ∀ i ∈ s, i+1 ∉ s

def phase (s : Finset (ZMod n)) := (-1:ℤ)^s.card

theorem phase_cases (s : Finset (ZMod n)) : phase s = 1 ∨ phase s = -1 := by
  unfold phase
  induction s.card with
  | zero => simp
  | succ _ h =>
    rw [pow_succ]
    rcases h with h | h <;> simp [h]

theorem add_phase {s : Finset (ZMod n)} {i} (hi : i ∉ s) :
    phase (insert i s) = -phase s := by
  simp [phase, Finset.card_insert_of_not_mem hi, pow_succ]

theorem erase_phase {s : Finset (ZMod n)} {i} (hi : i ∈ s) :
    phase (s.erase i) = -phase s := by
  have h := add_phase (show i ∉ s.erase i by simp)
  rw [Finset.insert_erase hi] at h
  linarith

variable [NeZero n]

instance (s : Finset (ZMod n)) : Decidable (indep s) := by
  unfold indep
  infer_instance

def indicator : Finset (ZMod n) ≃ (ZMod n → Bool) where
  toFun s i := decide (i ∈ s)
  invFun x := Finset.univ.filter fun i => x i = true
  left_inv s := by ext i; simp
  right_inv x := by ext i; simp

def sector (n : ℕ) [NeZero n] (p : ℤ) := Finset.univ.filter fun s : Finset (ZMod n) =>
  indep s ∧ phase s = p

theorem selected {s : Finset (ZMod n)} {p} : s ∈ sector n p ↔ indep s ∧ phase s = p := by
  simp [sector]

theorem assignment (s : Finset (ZMod n)) :
    (∏ i, edge (indicator s i) (indicator s (i+1))) = if indep s then phase s else 0 := by
  by_cases h : indep s
  · rw [if_pos h]
    have w : ∀ i, edge (indicator s i) (indicator s (i+1)) = if i ∈ s then -1 else 1 := by
      intro i
      by_cases hi : i ∈ s
      · simp [indicator, edge, hi, h i hi]
      simp [indicator, edge, hi]
    simp only [w, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const, phase]
  rw [if_neg h]
  unfold indep at h
  push_neg at h
  obtain ⟨i,hi,hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator, edge, hi, hj])

theorem balance :
    ((sector n 1).card:ℤ) - (sector n (-1)).card =
    ∑ x : ZMod n → Bool, ∏ i, edge (x i) (x (i+1)) := by
  rw [← indicator.sum_comp]
  have c (m : ℤ) : ((sector n m).card:ℤ) =
      ∑ s : Finset (ZMod n), if indep s ∧ phase s = m then (1:ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [c, c, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [assignment s]
  rcases phase_cases s with h|h <;> by_cases k : indep s <;> simp [h,k]

theorem imbalance : (sector n 1).card ≠ (sector n (-1)).card := by
  intro h
  have t := balance (n := n)
  rw [h, sub_self] at t
  cases n with
  | zero => exact NeZero.ne 0 rfl
  | succ m =>
    have u : (∑ x : Fin (m+1) → Bool, ∏ i, edge (x i) (x (i+1))) = 0 := t.symm
    exact trace_ne m ((cycle_sum m).symm.trans u)

end Cycle
end SmallCoupling
