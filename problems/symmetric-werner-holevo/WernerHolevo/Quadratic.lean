import WernerHolevo.Core
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! A dyadic existence certificate for a sparse homogeneous quadratic system.
Coordinates 0 and 1 are reserved for the constants one and zero. -/
namespace Quad

structure Term where
  minus : Bool
  x : ℕ
  y : ℕ

abbrev Poly := List Term

def eval {K : Type} [Ring K] (x : ℕ → K) : Poly → K
  | [] => 0
  | m::p =>
      (if m.minus then -(x m.x * x m.y) else x m.x * x m.y) + eval x p

def lin {K : Type} [Ring K] (x h : ℕ → K) : Poly → K
  | [] => 0
  | m::p =>
      let a := x m.x * h m.y + x m.y * h m.x
      (if m.minus then -a else a) + lin x h p

def Q : ℤ := 2^100
def A : ℤ := 2^130
def B : ℤ := 2^42
def F : ℤ := 2^127
def H : ℤ := 2^119

structure Data where
  center : ℕ
  directions : ℕ → ℕ

namespace Data

def point (D : Data) (k : ℕ) : ℤ :=
  if k=0 then Q else if k=1 then 0 else
    (((D.center >>> (103*k)) % (2^103) : ℕ) : ℤ) - 2^102

def step (D : Data) (j k : ℕ) : ℤ :=
  if k < 2 then 0 else
    (((D.directions j >>> (43*k)) % (2^43) : ℕ) : ℤ) - B

theorem step_bound (D : Data) (j k : ℕ) : |D.step j k| ≤ B := by
  rw [step,abs_le]
  have h := Nat.mod_lt (D.directions j >>> (43*k)) (by decide : 0 < 2^43)
  unfold B
  split <;> omega

end Data

variable {N : ℕ}

def defect (D : Data) (i j : ℕ) (p : Poly) :=
  (if i=j then A else 0) - lin D.point (D.step j) p

def Test (D : Data) (N i : ℕ) (p : Poly) : Prop :=
  p.length ≤ 64 ∧ |eval D.point p| ≤ F ∧ ∀ j : Fin N, |defect D i j.val p| ≤ H

def Checked (D : Data) (system : Fin N → Poly) :=
  ∀ i, Test D N i.val (system i)

def Solves (system : Fin N → Poly) (x : ℕ → ℝ) :=
  x 0 = 1 ∧ x 1 = 0 ∧ ∀ i, eval x (system i) = 0

def ExistsSolution (system : Fin N → Poly) := ∃ x, Solves system x

end Quad

end WernerHolevo
