import SparseWH.Certificate
import SparseWH.BowDraw

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Bow

open Insert

def nine_p : Fin 9 → Mark :=
  ![⟨9,0⟩,⟨0,0⟩,⟨12,0⟩,⟨11,0⟩,⟨0,8⟩,⟨10,0⟩,⟨20,0⟩,⟨7,0⟩,⟨16,0⟩]

def nine_q : Fin 9 → Mark :=
  ![plain,⟨6,0⟩,⟨7,8⟩,plain,⟨6,0⟩,⟨8,0⟩,plain,⟨1,0⟩,⟨6,0⟩]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem start : Cycle.Cert (labels 1) 5 9 := by
  refine ⟨by decide,nine_p,nine_q,?_,?_,?_,Assigned.of_check ?_⟩
  · decide +kernel
  · unfold Field.separated
    decide +kernel
  · unfold Field.spaced
    decide +kernel
  unfold Assigned.check
  decide +kernel

theorem packed {k : ℕ} (hk : 9 ≤ k) (he : k%2=1) :
    Slim 3 (disjoint E (Ports.cyclic k)) := by
  have h : Cycle.Cert (labels 1) (Fintype.card X) k := by
    rw [show Fintype.card X=5 by simp [X,Route.Core,Sites]]
    exact start.expand hk he
  exact h.slim (drawing 1) (thin 1) (live 1)

end Bow

end SparseWH
