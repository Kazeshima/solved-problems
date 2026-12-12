import UnitalOrders.Squares

/-! # Exact coefficient checks in the free algebra -/

open Matrix TraceSchur
open scoped Matrix ComplexOrder

namespace UnitalOrders
namespace Lift
open Free SingularTrace
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem first_check : (liftPair.x - outX).isZero = true := by
  decide +kernel

theorem second_check : (liftPair.y - outY).isZero = true := by
  decide +kernel

theorem expand {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Inputs ι) :
    pairing g liftPair = tr (g.x * read g outX) + tr (g.y * read g outY) := by
  rw [pairing,certified g first_check, certified g second_check]

end Lift

end UnitalOrders
