import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The periodic extended Nicolai model in a finite complex Hilbert space.
The two operators per cell are the odd-site annihilator and minus the
even-site creator. The latter is a hole annihilator. -/

noncomputable section

namespace SmallCoupling

open ContinuousLinearMap

abbrev Op (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  V →L[ℂ] V

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

def ac (a b : Op V) := a*b+b*a

def comm (a b : Op V) := a*b-b*a

def energy (a : Op V) (w : V) : ℝ := ‖a w‖^2 + ‖star a w‖^2

def Ground (a : Op V) (e : ℝ) : Prop :=
  (∃ w, ‖w‖ = 1 ∧ energy a w = e) ∧ ∀ w, ‖w‖ = 1 → e ≤ energy a w

/-- All two-mode families satisfying the canonical anticommutation relations
are allowed. No purity or nondegeneracy assumption on the ground level. -/
structure Chain (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] where
  x : ZMod n → Op V
  h : ZMod n → Op V
  xx : ∀ i j, ac (x i) (x j) = 0
  hh : ∀ i j, ac (h i) (h j) = 0
  xh : ∀ i j, ac (x i) (h j) = 0
  xd : ∀ i j, ac (x i) (star (x j)) = if i = j then 1 else 0
  hd : ∀ i j, ac (h i) (star (h j)) = if i = j then 1 else 0
  xhd : ∀ i j, ac (x i) (star (h j)) = 0

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def q (i : ZMod n) := L.x i * L.x (i+1) * L.h i

def Q₀ := ∑ i, L.q i

def U := ∑ i, L.x i

def Q (g : ℝ) : Op V := L.Q₀ + g • L.U

def px (i : ZMod n) := star (L.x i) * L.x i

def ph (i : ZMod n) := star (L.h i) * L.h i

/-- Hole occupation on an odd site. -/
def hole (i : ZMod n) := L.x i * star (L.x i)

def charge (i : ZMod n) := L.px i - L.ph i - L.ph (i-1)

def diff (i : ZMod n) := L.charge i - L.charge (i+1)

def S₀ := ∑ i, L.diff i * L.h i

def S (g : ℝ) : Op V := L.S₀ + g • star L.U

end Chain
end SmallCoupling
