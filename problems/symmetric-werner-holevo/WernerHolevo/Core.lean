import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-- The family is indexed by a finite set of vertices. -/
abbrev Mat (V : Type) := V → V → ℂ

open scoped Classical

def pick (p : Prop) : ℂ := if p then 1 else 0
@[simp] theorem pick_yes {p : Prop} (hp : p) : pick p = 1 := if_pos hp
@[simp] theorem pick_no {p : Prop} (hp : ¬p) : pick p = 0 := if_neg hp

def pair {V : Type} (a b c d : V) : ℂ :=
  pick (a = c ∧ b = d) + pick (a = d ∧ b = c)

def Same {V : Type} (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem pair_zero {V : Type} {a b c d : V} (h : ¬ Same a b c d) :
    pair a b c d = 0 := by
  rw [pair, pick_no (mt Or.inl h), pick_no (mt Or.inr h), zero_add]

theorem pair_self {V : Type} (a b : V) :
    pair a b a b = 1 + pick (a = b) := by
  unfold pair
  simp [eq_comm (a := b)]

theorem pair_swap {V : Type} (a b c d : V) :
    pair a b d c = pair a b c d := add_comm _ _

/-- Symmetry is included because it is a goal of the construction. -/
structure Good {V : Type} [Fintype V] (M : Mat V) : Prop where
  symm : ∀ a b, M a b = M b a
  gram : ∀ a c, ∑ b, M a b * conj (M c b) = pick (a = c)

/-- A phasor of a fixed frequency in two layers. -/
structure Slot where
  freq : ℕ
  amp : Bool → ℂ

namespace Slot

def empty : Slot := ⟨0,fun _ => 0⟩
def live (s : Slot) : Prop := ∃ t, s.amp t ≠ 0
def atPhase (s : Slot) (t : Bool) (z : ℂ) := s.amp t * z ^ s.freq
def inner (s u : Slot) : ℂ := ∑ t, s.amp t * conj (u.amp t)
def bump (f : ℕ) (s : Slot) : Slot := ⟨s.freq + f, s.amp⟩

@[simp] theorem empty_dead : ¬empty.live := by simp [empty,live]
@[simp] theorem empty_value (t z) : empty.atPhase t z = 0 := by simp [atPhase, empty]
theorem dead {s : Slot} (hs : ¬s.live) (t) : s.amp t = 0 := not_ne_iff.mp fun h => hs ⟨t,h⟩
@[simp] theorem bump_live (s : Slot) (f : ℕ) : (s.bump f).live ↔ s.live := Iff.rfl
@[simp] theorem bump_freq (s : Slot) (f : ℕ) : (s.bump f).freq = s.freq + f := rfl
@[simp] theorem bump_inner (s u : Slot) (f g : ℕ) :
    (s.bump f).inner (u.bump g) = s.inner u := rfl
@[simp] theorem bump_value (s : Slot) (f : ℕ) (t z) :
    (s.bump f).atPhase t z = s.atPhase t z * z^f := by
  simp [atPhase, bump, pow_add, mul_assoc]

end Slot

abbrev Chart (V : Type) := V → V → Slot

def UnitPhase (z : ℂ) : Prop := z * conj z = 1

structure Valid {V : Type} [Fintype V] (P : Chart V) (width : ℕ) : Prop where
  symm : ∀ a b, P a b = P b a
  gram : ∀ t z, UnitPhase z → ∀ a c,
    ∑ b, (P a b).atPhase t z * conj ((P c b).atPhase t z) = pick (a = c)
  bound : ∀ a b, (P a b).live → (P a b).freq < width
  weight : ∀ a b, (P a b).live → 2 * (P a b).inner (P a b) = 1 + pick (a = b)
  orth : ∀ a b c d, (P a b).live → (P c d).live → (P a b).freq = (P c d).freq →
    ¬ Same a b c d → (P a b).inner (P c d) = 0

/-- A packet consists of a valid chart whose width equals its dimension. -/
structure Packet (V : Type) [Fintype V] where
  chart : Chart V
  valid : Valid chart (Fintype.card V)

def Packet.covers {V : Type} [Fintype V] (P : Packet V) (a b : V) :=
  (P.chart a b).live

/-- Column covariance on a prescribed set of directed pairs. -/
structure Table (V R : Type) [Fintype V] [Fintype R] where
  entry : R → Mat V
  covers : V → V → Prop
  good : ∀ r, Good (entry r)
  coeff : ∀ a b c d,
    2 * (∑ r, entry r a b * conj (entry r c d)) =
      Fintype.card V * pick (covers a b) * pair a b c d

/-- A realization by exactly n(n+1)/2 equally weighted symmetric unitaries. -/
def Optimal (V : Type) [Fintype V] : Prop :=
  ∃ (R : Type) (_ : Fintype R), ∃ T : Table V R,
    (∀ a b, T.covers a b) ∧ 2 * Fintype.card R = Fintype.card V * (Fintype.card V + 1)

end WernerHolevo
