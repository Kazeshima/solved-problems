import SparseWH.Certificate

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Tri

open Loops Triangle

def tricolor : X → Mark := ![⟨1,4⟩,⟨2,8⟩,⟨4,0⟩]

theorem gauge : Gauge tricolor 1 M (Subtype.val : Edge → X × X) where
  good := good
  enough := by
    have h : ∀ a b, 1 ≤ (tricolor a).freq + (tricolor b).freq := by decide +kernel
    exact fun a b _ => h a b
  size := fun a b _ => size a b
  hits := Triangle.gauge.hits

def labels := Drawing.flatTag ∘ paintEdge tricolor 1 (Subtype.val : Edge → _)

open Insert

def eight_p : Fin 8 → Mark :=
  ![⟨10,0⟩,⟨1,0⟩,⟨16,0⟩,⟨12,0⟩,⟨5,0⟩,⟨14,0⟩,⟨0,0⟩,⟨9,0⟩]

def eight_q : Fin 8 → Mark :=
  ![plain,⟨1,4⟩,⟨2,8⟩,plain,⟨1,8⟩,⟨1,0⟩,plain,⟨8,0⟩]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem start : Cycle.Cert labels 3 8 := by
  refine ⟨by decide,eight_p,eight_q,?_,?_,?_,Assigned.of_check ?_⟩
  · decide +kernel
  · unfold Field.separated
    decide +kernel
  · unfold Field.spaced
    decide +kernel
  unfold Assigned.check
  decide +kernel

theorem packed {k : ℕ} (hk : 8 ≤ k) (he : k%2=0) :
    Slim 3 (disjoint (fun _ _ : X => True) (Ports.cyclic k)) := by
  have h : Cycle.Cert labels (Fintype.card X) k := by
    rw [Fintype.card_fin]
    exact start.expand hk he
  apply h.slim (Drawing.fromFlat gauge.paint)
  · intro t a
    exact (width_le_card _).trans (by simp [X])
  exact fun a b _ => gauge.live (active a b)

end Tri

end SparseWH
