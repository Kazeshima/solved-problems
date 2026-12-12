import SparseWH.Axes
import SparseWH.Ink

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Axis

/-- Label a directed edge by its actual frequency, and identify which
    two-layer amplitude space it occupies. -/
def label (d e x y : Bool) (m : Mark) : Tag :=
  ⟨m.freq, if d then if e then .flat m.angle else .solo (!y) else .solo x⟩

def paint (d e x y : Bool) (m : Mark) : Slot :=
  ⟨m.freq,fun t => u d t x * v e t y * layer t m.angle⟩

theorem fits (d e x y m) : (label d e x y m).fits (paint d e x y m) := by
  refine ⟨rfl,?_⟩
  cases d
  · simp [label,paint,Ink.fits,u]
  cases e
  · simp [label,paint,Ink.fits,v]
  refine ⟨u true false x * v true false y,?_⟩
  simp [u,v,paint]

theorem weight {d e : Bool} (hd : d || e) (x y m) :
    2 * (paint d e x y m).inner (paint d e x y m) = 1 := by
  simp only [Slot.inner,paint,(layer_unit _ _).scale]
  cases d <;> cases e <;> cases x <;> cases y <;>
    norm_num [u,v,Fintype.sum_bool,map_ofNat] at *

theorem live {d e : Bool} (hd : d || e) (x y m) : (paint d e x y m).live := by
  by_contra hn
  have h := weight hd x y m
  simp [Slot.inner,Slot.dead hn] at h

theorem forward (d e x y m t z) :
    (paint d e x y m).atPhase t z =
      vertexPhase t z m * u d t x * v e t y := by
  unfold paint Slot.atPhase vertexPhase
  dsimp
  ring

end Axis

end SparseWH
