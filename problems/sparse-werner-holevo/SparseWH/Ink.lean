import WernerHolevo.Inks
import WernerHolevo.Triangle

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

open Loops

/-- On pair b, the 2-by-2 block either interacts with the center or is
    an independent unitary. The flag k is true on its diagonal. -/
def pairAmp (b k t : Bool) : ℂ :=
  if k then if t=b then 1/2 else imSqrt 3/2
  else if t=b then -1/2 else if b then -1/2 else 1/2

inductive Ink
  | flat (angle : ℕ)
  | solo (t : Bool)
  | wing (b k : Bool)
  deriving DecidableEq

structure Tag where
  freq : ℕ
  ink : Ink
  deriving DecidableEq

namespace Ink

def apart : Ink → Ink → Bool
  | .flat i, .flat j => decide (i%16=(j+8)%16)
  | .solo i, .solo j => i != j
  | .wing b k, .wing c l => (b != c) && (k == l)
  | _, _ => false

def fits (s : Slot) : Ink → Prop
  | .flat i => ∃ c, ∀ t, s.amp t = c * layer t i
  | .solo t => s.amp (!t) = 0
  | .wing b k => ∀ t, s.amp t = pairAmp b k t

theorem orth {s u : Slot} {i j : Ink} (hs : fits s i) (hu : fits u j)
    (h : i.apart j = true) : s.inner u = 0 := by
  cases i <;> cases j <;> simp only [apart, fits, Bool.false_eq_true] at h hs hu
  · rename_i i j
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ := hu
    have e : Mark.opposite ⟨0,i⟩ ⟨0,j⟩ := of_decide_eq_true h
    simp only [Slot.inner,hx,hy]
    exact Mark.tint_orth e x y
  · rename_i i j
    cases i <;> cases j <;> simp_all [Slot.inner, Fintype.sum_bool]
  rename_i b k c l
  obtain ⟨hb,rfl⟩ := (show b ≠ c ∧ k=l by simpa using h)
  cases b <;> cases c <;> cases k <;>
    simp_all [Slot.inner, Fintype.sum_bool, pairAmp] <;> ring

end Ink

def Tag.fits (m : Tag) (s : Slot) := s.freq = m.freq ∧ m.ink.fits s

structure Assigned {A : Type} (L : A → Tag) (n : ℕ) : Prop where
  bound : ∀ a, (L a).freq < n
  apart : ∀ a b, a ≠ b → (L a).freq = (L b).freq → (L a).ink.apart (L b).ink = true

def Assigned.check {A : Type} (L : A → Tag) (n : ℕ) :=
  (∀ a, (L a).freq < n) ∧
   ∀ a b, a ≠ b → (L a).freq = (L b).freq → (L a).ink.apart (L b).ink = true

theorem Assigned.of_check {A : Type} {L : A → Tag} {n}
    (h : check L n) : Assigned L n := ⟨h.1,h.2⟩

end SparseWH
