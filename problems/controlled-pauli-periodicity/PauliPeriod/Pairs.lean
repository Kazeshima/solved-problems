import PauliPeriod.Overflow
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.GroupTheory.Perm.Basic

/-! A reversible second-order update and its exact period. -/

namespace PauliPeriod

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem twice (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : Bit => c • x) (cancel 1)

theorem twice_right (x y : V) : x + y + y = x := by rw [add_assoc, twice, add_zero]

def pair (F : V → V) : Equiv.Perm (V × V) where
  toFun p := (p.2, p.1 + F p.2)
  invFun p := (p.2 + F p.1, p.1)
  left_inv p := by simp only [twice_right]
  right_inv p := by simp only [twice_right]

theorem pair_apply (F : V → V) (x : V × V) : pair F x = (x.2, x.1 + F x.2) := rfl

theorem pair_orbit (F : V → V) (x : V × V) {t : ℕ} :
    (pair F ^ (t+1)) x = pair F ((pair F ^ t) x) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

variable (m : ℕ)

abbrev Counter (m : ℕ) := Reg m × Reg m

def mainGate : Equiv.Perm (Counter m) := pair f

theorem both (x : Counter m) :
    Drives 1 1 (fun t => ((mainGate m ^ t) x).1) ∧
    Drives 1 1 (fun t => ((mainGate m ^ t) x).2) := by
  constructor <;> intro i <;> funext t <;>
    rw [dyadic, pow_one, show t + 2 = t + 1 + 1 by omega] <;>
    simp only [mainGate, pair_orbit, pair_apply, Pi.add_apply] <;>
    rw [add_right_comm, cancel, zero_add]

theorem counter_tick (x : Counter m) :
    (mainGate m ^ clock m 1) x = x + (tick m, tick m) := by
  have a := (both m x).1.moves 0
  have b := (both m x).2.moves 0
  simp only [zero_add, pow_zero, Equiv.Perm.one_apply] at a b
  exact Prod.ext a b

theorem counter_nontrivial : mainGate m ^ clock m 1 ≠ 1 := by
  intro e
  have g := counter_tick m 0
  rw [e, Equiv.Perm.one_apply, zero_add] at g
  exact tick_ne m (congrArg Prod.fst g.symm)

theorem counter_order : mainGate m ^ (2^(1+height m+m+1)) = 1 := by
  rw [pow_succ, pow_mul, sq, show 2^(1+height m+m) = clock m 1 from rfl]
  ext x : 1
  rw [Equiv.Perm.mul_apply, counter_tick, counter_tick, twice_right, Equiv.Perm.one_apply]

end PauliPeriod
