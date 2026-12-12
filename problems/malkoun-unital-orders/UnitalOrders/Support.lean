import UnitalOrders.Lifted

/-! # Diagonal supporting inequalities at the cubic term -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
theorem diagR_sq (p x w : ι → ℝ) (hw : ∀ i, p i * x i ^ 2 = w i) :
    diagR x * diagR (fun i => p i * x i) = diagR w ∧
    diagR (fun i => p i * x i) * diagR (fun i => p i * x i) = diagR w * diagR p := by
  simp only [diagR_mul]
  constructor <;> apply congrArg diagR <;> funext i <;> rw [← hw i] <;> ring

/-- All admissible tests on the diagonal of the comparison matrix. -/
theorem support (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) {p w : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hl : lhs A B C = diagR p) (hw : Admissible p w) :
    (∑ i, (rhs A B C i i).re * w i) ≤ ∑ i, p i * w i := by
  obtain ⟨x,hx,hxy⟩ := tests hp hw
  have v := weighted_trace a b c e hxy (by rw [hl,diagR_mul])
  obtain ⟨h1,h2⟩ := diagR_sq p x w hx
  rw [h1,h2] at v
  have hr : rhs A B C = (5:ℤ) • squares A B C := by rw [rhs,prodM,e,one_mul]
  have z : tr (diagR w * rhs A B C) = 5 * tr (diagR w * squares A B C) := by
    rw [hr,mul_smul_comm,tr_int,Int.cast_ofNat]
  rw [← z,tr_diagR,tr_diagR] at v
  simpa only [diagR,diagonal_apply_eq,Complex.ofReal_re,mul_comm] using v

end
end UnitalOrders
