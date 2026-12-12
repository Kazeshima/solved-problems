import TraceSchur.Quintic.Combine

/-! # Integral powers of a unitary in a real matrix trace -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Uni (ι : Type*) [Fintype ι] [DecidableEq ι] := unitaryGroup ι ℂ

def pw (W : Uni ι) (m : ℤ) := ((W ^ m : Uni ι) : Mat ι)

@[simp] theorem pw_zero (W : Uni ι) : pw W 0 = 1 := by
  rw [pw,_root_.zpow_zero]
  rfl

@[simp] theorem pw_one (W : Uni ι) : pw W 1 = (W : Mat ι) := by
  rw [pw,_root_.zpow_one]

theorem pw_add (W : Uni ι) (m n : ℤ) : pw W (m+n) = pw W m * pw W n := by
  rw [pw,_root_.zpow_add]
  rfl

theorem pw_neg (W : Uni ι) (m : ℤ) : pw W (-m) = (pw W m)ᴴ := by
  rw [pw,_root_.zpow_neg]
  rfl

end
end SingularTrace
