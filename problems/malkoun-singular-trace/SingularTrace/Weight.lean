import SingularTrace.GridTerms

/-! # The positive and negative spectral parts in the coefficient table -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace

def positiveGrid (h : Route) (q : Grid) : Tally :=
  .add (gridTerms h (linear 4 q) 0)
    (.add (gridTerms h (linear (-1) q) 1)
      (.add (gridTerms h (linear (-1) q) 2) (gridTerms h q 3)))

noncomputable section

open TraceSchur.Quintic.Six
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Uni ι)

theorem block_p (u : Six ι) (q : Grid) :
    block W u q u.p = 4 * block W u q u.a - block W u q u.b - block W u q u.c +
      block W u q u.x := by
  have step (X Y : Mat ι) : pair u.p X Y = 4 * pair u.a X Y + (-1) * pair u.b X Y +
      (-1) * pair u.c X Y + pair u.x X Y := by
    simp only [p, pair, tr, add_mul, sub_mul, smul_mul_assoc, trace_smul,
      trace_add, trace_sub, Complex.add_re, Complex.sub_re, Complex.re_zsmul]
    norm_num [zsmul_eq_mul]
    ring
  simp only [block, step, form_add, form_mul]
  ring

theorem block_linear (u : Six ι) (q : Grid) (c : ℤ) (D : Mat ι) :
    block W u (linear c q) D = c * block W u q D := by
  simp only [block, form, linear, Int.cast_mul, mul_assoc, total_mul]

theorem positive_eval {u : Six ι} (hu : u.Herm) (h : Route) (q : Grid) :
    (positiveGrid h q).eval (SingularTrace.price W u) = orbit (fun v => block W v q v.p) u := by
  simp only [positiveGrid, Tally.eval_add, grid_eval W hu, orbit, block_linear,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, block_p]
  have ea (v : Six ι) : v.get 0 = v.a := rfl
  have eb (v : Six ι) : v.get 1 = v.b := rfl
  have ec (v : Six ι) : v.get 2 = v.c := rfl
  have ex (v : Six ι) : v.get 3 = v.x := rfl
  simp only [ea,eb,ec,ex]
  ring

private theorem cancel_value {u : Six ι} (hu : u.Ortho) (b : Letter) (r s : Shift) :
    4 * SingularTrace.value W u ⟨3,0,b,2,r,s⟩ - SingularTrace.value W u ⟨3,1,b,2,r,s⟩ -
      SingularTrace.value W u ⟨3,2,b,2,r,s⟩ + SingularTrace.value W u ⟨3,3,b,2,r,s⟩ = 0 := by
  let Z := pw W (val r) * (u.get b * pw W (val s))
  have e : tr (u.x * (u.p * Z)) = 0 := by
    rw [← mul_assoc, show u.x * u.p = 0 from hu, zero_mul]
    simp [tr]
  simp only [SingularTrace.value, show val 2 = 0 by rfl, pw_zero, mul_one, mul_assoc]
  change 4 * tr (u.x * (u.a * Z)) - tr (u.x * (u.b * Z)) - tr (u.x * (u.c * Z)) +
    tr (u.x * (u.x * Z)) = 0
  simp only [p, add_mul, sub_mul, mul_add, mul_sub, tr_add, tr_sub,
    smul_mul_assoc, mul_smul_comm] at e
  have z4 (A : Mat ι) : tr ((4 : ℤ) • A) = 4 * tr A := by
    simp only [tr, trace_smul, Complex.re_zsmul]
    norm_num [zsmul_eq_mul]
  rw [z4] at e
  exact e

theorem cancel_eval {u : Six ι} (hu : u.Herm) (ho : All Ortho u) (h : Route) (t : Relation) :
    (cancel h t).eval (SingularTrace.price W u) = 0 := by
  rcases t with ⟨k,b,r,s⟩
  rcases ho with ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩
  have e : 4 * SingularTrace.sym W u ⟨3,0,b,2,r,s⟩ - SingularTrace.sym W u ⟨3,1,b,2,r,s⟩ -
      SingularTrace.sym W u ⟨3,2,b,2,r,s⟩ + SingularTrace.sym W u ⟨3,3,b,2,r,s⟩ = 0 := by
    unfold SingularTrace.sym orbit
    linarith only [cancel_value W a₁ b r s, cancel_value W a₂ b r s, cancel_value W a₃ b r s,
      cancel_value W a₄ b r s, cancel_value W a₅ b r s, cancel_value W a₆ b r s]
  simp only [cancel, Tally.eval_add, put_eval W hu, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  linear_combination (k : ℝ) * e

end
end SingularTrace
