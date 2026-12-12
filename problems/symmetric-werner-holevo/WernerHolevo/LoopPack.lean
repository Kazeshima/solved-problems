import WernerHolevo.Square

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Loops

open Square

def triEdge (_a _b : Triangle.X) : Prop := True

def packFrequencies :=
  Sum.elim (paintEdge Triangle.marks 1
      (Subtype.val : Triangle.Edge → Triangle.X × Triangle.X))
    (Sum.elim (paintEdge m₁ 0 pos)
      (Sum.elim (paintEdge m₂ 0 pos) (paintEdge m₃ 0 pos)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem packAlloc : Allocation packFrequencies 15 := by
  apply Allocation.of_check
  unfold Allocation.check
  decide +kernel

theorem pack :
    Feasible (disjoint triEdge (disjoint Adj (disjoint Adj Adj))) := by
  apply (Triangle.gauge.paint.join ((gauge m₁).paint.join
    ((gauge m₂).paint.join (gauge m₃).paint))).feasible
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Triangle.X,
      Fintype.card_fin,Square.X]
    exact packAlloc
  rintro (a|a) (b|b) hab
  · exact Triangle.gauge.live (Triangle.active _ _)
  · exact False.elim hab
  · exact False.elim hab
  rcases a with a|a <;> rcases b with b|b
  · exact (gauge m₁).live ((active _ _).mpr hab)
  · exact False.elim hab
  · exact False.elim hab
  rcases a with a|a <;> rcases b with b|b
  · exact (gauge m₂).live ((active _ _).mpr hab)
  · exact False.elim hab
  · exact False.elim hab
  exact (gauge m₃).live ((active _ _).mpr hab)

end Loops

end WernerHolevo
