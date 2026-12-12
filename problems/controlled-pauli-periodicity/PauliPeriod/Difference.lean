import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Binary finite differences. A stream of degree `d` has constant
`d`-th forward difference equal to one. -/

namespace PauliPeriod

abbrev Bit := ZMod 2
abbrev Stream := ℕ → Bit

@[simp] theorem cancel (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem cancel₂ (x y : Bit) : x + y + y = x := by rw [add_assoc, cancel, add_zero]

def diff (s : Stream) : Stream := fun t => s (t+1) + s t

def Lead (s : Stream) (d : ℕ) : Prop := diff^[d] s = 1

@[simp] theorem diff_zero : diff 0 = 0 := by
  funext t
  exact add_zero _

@[simp] theorem diff_one : diff 1 = 0 := by
  funext t
  exact cancel _

theorem dyadic (r : ℕ) (s : Stream) (t : ℕ) :
    diff^[2^r] s t = s (t + 2^r) + s t := by
  induction r generalizing s t with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, ih]
    rw [← add_assoc, cancel₂, add_assoc]

namespace Lead

variable {s u : Stream} {a b d : ℕ}

theorem flat : Lead 1 0 := rfl

theorem after (h : Lead s a) (l : a < d) : diff^[d] s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt l)
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
    show diff^[a] s = 1 from h, diff_one]
  exact Function.iterate_fixed diff_zero k

theorem period (h : Lead s a) (l : a < 2^d) (t : ℕ) : s (t + 2^d) = s t := by
  have e := dyadic d s t
  rw [h.after l] at e
  exact add_right_cancel (e.symm.trans (cancel (s t)).symm)

theorem flip (h : Lead s (2^d)) (t : ℕ) : s (t + 2^d) + s t = 1 := by
  rw [← dyadic]
  exact congrFun h t

theorem shift (h : Lead s a) (r : ℕ) : Lead (fun t => s (t+r)) a := by
  let f : Stream → Stream := fun x t => x (t+r)
  have e : Function.Commute diff f := by
    intro x
    funext t
    change x (t+1+r) + x (t+r) = x (t+r+1) + x (t+r)
    rw [Nat.add_right_comm]
  change diff^[a] (f s) = 1
  rw [e.iterate_left a s, show diff^[a] s = 1 from h]
  rfl

theorem integrate (h : Lead u d) (r : ℕ) (e : diff^[r] s = u) : Lead s (d+r) := by
  unfold Lead
  rw [Function.iterate_add_apply, e]
  exact h

end Lead
end PauliPeriod
