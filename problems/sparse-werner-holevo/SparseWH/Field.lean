import SparseWH.Duo
import SparseWH.Weave
import WernerHolevo.Network

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Field

open Ports

variable {X : Type} (P : Network X)

def dense (i : X) : Bool := decide (0 < (P.step i).freq)
def separated := ∀ i, dense P i || dense P (P.turn i)
def spaced := ∀ i, ¬ (dense P i && dense P (P.turn i) && dense P (P.turn (P.turn i)))

def tag (k : X × Bool × Bool) :=
  Axis.label (dense P k.1) (dense P (P.turn k.1)) k.2.1 k.2.2 (P.label k)

def arrow (a b : X × Bool) :=
  Axis.paint (dense P a.1) (dense P b.1) a.2 b.2 (P.paint a b)

variable [DecidableEq X]

def chart (a b : X × Bool) : Slot :=
  if P.turn a.1 = b.1 then arrow P a b else
    if P.turn b.1 = a.1 then arrow P b a else Slot.empty

theorem symm (a b : X × Bool) : chart P a b = chart P b a := by
  by_cases h : P.turn a.1 = b.1
  · simp [chart,h,P.no_back h]
  simp [chart,h]

theorem present (hs : separated P) (a b : X × Bool)
    (h : P.turn a.1 = b.1 ∨ P.turn b.1 = a.1) : (chart P a b).live := by
  rcases h with h|h
  · rw [chart, if_pos h]
    exact Axis.live (by rw [← h]; exact hs _) _ _ _
  rw [symm, chart, if_pos h]
  exact Axis.live (by rw [← h]; exact hs _) _ _ _

theorem forward (t z) {a b : X × Bool} (h : P.turn a.1 = b.1) :
    (chart P a b).atPhase t z =
      Axis.weave (dense P) t (wire P.turn (P.waves t z)) a b *
        P.wavesAt t z a * P.wavesAt t z b := by
  rw [chart, if_pos h,arrow,Axis.forward,Network.paint,vertex_add,vertex_add]
  simp only [Axis.weave, wire, h, ↓reduceIte, if_neg (P.no_back h), Network.waves, Network.wavesAt]
  ring

theorem value (t z) (a b : X × Bool) :
    (chart P a b).atPhase t z =
      Axis.weave (dense P) t (wire P.turn (P.waves t z)) a b *
        P.wavesAt t z a * P.wavesAt t z b := by
  by_cases h : P.turn a.1 = b.1
  · exact forward P t z h
  by_cases k : P.turn b.1 = a.1
  · rw [symm, forward P t z k, Axis.weave_symm]
    ring
  simp [chart,h,k,Axis.weave,wire]

end Field

end SparseWH
