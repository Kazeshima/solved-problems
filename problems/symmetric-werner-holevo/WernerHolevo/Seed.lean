import WernerHolevo.Grow
import WernerHolevo.Five

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Ports

def seedO : Five.X → Mark :=
  ![⟨0,0⟩,⟨1,8⟩,⟨1,0⟩,⟨2,0⟩,⟨4,0⟩]
def seedE : Five.X → Mark :=
  ![⟨0,4⟩,⟨2,8⟩,⟨2,0⟩,⟨3,0⟩,⟨6,0⟩]

def L₃ : Fin 3 → Mark := ![⟨7,0⟩,⟨3,8⟩,⟨6,4⟩]
def R₃ : Fin 3 → Mark := ![A,⟨2,0⟩,⟨3,4⟩]
def L₄ : Fin 4 → Mark := ![⟨9,4⟩,⟨7,8⟩,⟨5,8⟩,⟨1,12⟩]
def R₄ : Fin 4 → Mark := ![A,⟨2,4⟩,⟨3,8⟩,⟨3,0⟩]
def L₀ : Fin 4 → Mark := ![⟨0,0⟩,⟨2,0⟩,⟨4,0⟩,⟨6,0⟩]
def R₀ : Fin 4 → Mark := ![A,B,A,B]

def short : Five.Edge → Mark := paintEdge seedO 1 Subtype.val
def long : Five.Edge → Mark := paintEdge seedE 2 Subtype.val

set_option maxHeartbeats 800000 in
theorem odd_start : Allocation (Sum.elim short
    (net (by decide : 3 ≤ 3) L₃ R₃).label) 11 := by
  apply Allocation.of_check
  unfold Allocation.check
  decide +kernel

set_option maxHeartbeats 800000 in
theorem even_start : Allocation (Sum.elim long
    (net (by decide : 3 ≤ 4) L₄ R₄).label) 13 := by
  apply Allocation.of_check
  unfold Allocation.check
  decide +kernel

set_option maxHeartbeats 800000 in
theorem blank_start : Allocation (Sum.elim (Empty.elim : Empty → Mark)
    (net (by decide : 3 ≤ 4) L₀ R₀).label) 8 := by
  apply Allocation.of_check
  unfold Allocation.check
  decide +kernel

end Ports

end WernerHolevo
