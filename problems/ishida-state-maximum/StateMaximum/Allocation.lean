import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The extended process of Section 21 on a deterministic sequence of
sampled receivers. The sequence need not consist of independent draws.
The extra index 'none' is the current offer.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α : Type} [DecidableEq α] (j : ℕ → α)

def flow : ℕ → ℕ × (α → ℕ)
  | 0 => (1,fun _ => 0)
  | t+1 =>
    let z := flow t
    (min z.1 (z.2 (j t)) + 1,Function.update z.2 (j t) (max z.1 (z.2 (j t))))

def current (t : ℕ) := (flow j t).1
def ordinary (t : ℕ) := (flow j t).2

def values (t : ℕ) (r : Option α) : ℕ := r.elim (current j t) (ordinary j t)
def small (t : ℕ) := min (current j t) (ordinary j t (j t))

@[simp] theorem current_zero : current j 0 = 1 := rfl
@[simp] theorem ordinary_zero : ordinary j 0 = fun _ => 0 := rfl

theorem current_next (t : ℕ) : current j (t+1) = small j t + 1 := rfl

theorem ordinary_next (t : ℕ) : ordinary j (t+1) =
    Function.update (ordinary j t) (j t) (max (current j t) (ordinary j t (j t))) := rfl

theorem ordinary_step (t : ℕ) (r : α) : ordinary j t r ≤ ordinary j (t+1) r := by
  rw [ordinary_next]
  by_cases h : r = j t
  · rw [h,Function.update_self]
    exact le_max_right _ _
  · rw [Function.update_of_ne h]

theorem ordinary_mono {s t : ℕ} (h : s ≤ t) (r : α) :
    ordinary j s r ≤ ordinary j t r := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (ordinary_step _ _ _)

/-- The smaller load at the second step is controlled by the original
two ordinary loads, even if the same receiver is sampled twice. -/
theorem two_draws (t : ℕ) :
    small j (t+1) ≤ min (ordinary j t (j t)) (ordinary j t (j (t+1))) + 1 := by
  have hm := min_le_right (current j t) (ordinary j t (j t))
  have hs : small j (t+1) ≤ small j t + 1 := min_le_left _ _
  by_cases he : j (t+1) = j t
  · rw [he,min_self]
    exact hs.trans (Nat.succ_le_succ hm)
  · have hu : small j (t+1) ≤ ordinary j (t+1) (j (t+1)) := min_le_right _ _
    rw [ordinary_next,Function.update_of_ne he] at hu
    rcases le_total (ordinary j t (j t)) (ordinary j t (j (t+1))) with h | h
    · rw [min_eq_left h]
      exact hs.trans (Nat.succ_le_succ hm)
    · rw [min_eq_right h]
      exact hu.trans (Nat.le_succ _)

theorem flow_agree {j' : ℕ → α} {t : ℕ} (h : ∀ s < t, j s = j' s) :
    flow j t = flow j' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flow,flow,ih (fun s hs => h s (by omega)),h t (by omega)]

variable [Fintype α]

/-- Every step adds a single unit to the lesser load in the multiset
of all loads. This identity applies to any additive potential. -/
theorem potential_step {R : Type} [AddCommMonoid R] (g : ℕ → R) (t : ℕ) :
    (∑ r : Option α, g (values j (t+1) r)) + g (small j t) =
      (∑ r : Option α, g (values j t r)) + g (small j t + 1) := by
  rw [Fintype.sum_option,Fintype.sum_option,← add_sum_erase _ _ (mem_univ (j t)),
    ← add_sum_erase (univ : Finset α) (fun r => g (values j t (some r))) (mem_univ (j t))]
  have he : (∑ r ∈ univ.erase (j t), g (values j (t+1) (some r))) =
      ∑ r ∈ univ.erase (j t), g (values j t (some r)) := by
    refine sum_congr rfl ?_
    intro r hr
    change g (ordinary j (t+1) r) = g (ordinary j t r)
    rw [ordinary_next,Function.update_of_ne (mem_erase.mp hr).1]
  rw [he]
  change g (current j (t+1)) + (g (ordinary j (t+1) (j t)) + _) + _ =
    g (current j t) + (g (ordinary j t (j t)) + _) + _
  rw [current_next,ordinary_next,Function.update_self]
  unfold small
  rcases le_total (current j t) (ordinary j t (j t)) with h | h
  · rw [min_eq_left h,max_eq_right h]
    ac_rfl
  · rw [min_eq_right h,max_eq_left h]
    ac_rfl

theorem load_sum (t : ℕ) : ∑ r : Option α, values j t r = t+1 := by
  induction t with
  | zero => rw [Fintype.sum_option]; simp [values]
  | succ t ih =>
    have h := potential_step j (fun x => x) t
    omega

end StateMaximum.Allocation
