import UnitalOrders.Eigen

/-! # A comparison of spectra against admissible supporting weights -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
theorem left_rotate (V : Uni ι) (A B C : Mat ι) :
    rotate V (lhs A B C) = lhs (rotate V A) (rotate V B) (rotate V C) := by
  simp only [lhs,cubes,sumM,rotate_add,rotate_int,rotate_power]

theorem right_rotate (V : Uni ι) (A B C : Mat ι) :
    rotate V (rhs A B C) = rhs (rotate V A) (rotate V B) (rotate V C) := by
  simp only [rhs,prodM,squares,sumM,rotate_mul,rotate_add,rotate_int,rotate_power]

theorem rotated_support (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) {V : Uni ι} {p w : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hl : rotate V (lhs A B C) = diagR p) (hw : Admissible p w) :
    (∑ i, (rotate V (rhs A B C) i i).re * w i) ≤ ∑ i, p i * w i := by
  have he : sumM (rotate V A) (rotate V B) (rotate V C) = 1 := by
    rw [sumM,← rotate_add,← rotate_add,← sumM,e,rotate,mul_one,unitary.coe_star_mul_self]
  rw [left_rotate] at hl
  rw [right_rotate]
  exact support (a.conjTranspose_mul_mul_same (V : Mat ι))
    (b.conjTranspose_mul_mul_same (V : Mat ι)) (c.conjTranspose_mul_mul_same (V : Mat ι))
    he hp hl hw

theorem mix_rotated {M : Mat ι} (h : M.IsHermitian) (V : Uni ι) (i : ι) :
    (rotate V M i i).re = ∑ j, mix (star V * h.eigenvectorUnitary) i j * h.eigenvalues j := by
  have z : M = (h.eigenvectorUnitary : Mat ι) * diagR h.eigenvalues *
      star (h.eigenvectorUnitary : Mat ι) := h.spectral_theorem
  rw [← mix_diag]
  conv_lhs => rw [rotate,z]
  simp only [show ((star V * h.eigenvectorUnitary : Uni ι) : Mat ι) =
    star (V : Mat ι) * (h.eigenvectorUnitary : Mat ι) from rfl,
    Matrix.star_mul,star_star,mul_assoc]

/-- Every admissible weight has a good matching of the two spectra.
The matching may depend on the weight. -/
def Supports (p q : ι → ℝ) :=
  ∀ w, Admissible p w → ∃ σ : Equiv.Perm ι, (∑ i, q (σ i) * w i) ≤ ∑ i, p i * w i

theorem spectral_support (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef)
    (e : sumM A B C = 1) :
    Supports (left_positive a b c e).1.eigenvalues (right_positive a b c e).1.eigenvalues := by
  intro w hw
  have hl := left_positive a b c e
  have hr := right_positive a b c e
  let V := hl.1.eigenvectorUnitary
  have u : rotate V (lhs A B C) = diagR hl.1.eigenvalues :=
    hl.1.star_mul_self_mul_eq_diagonal
  have s := rotated_support a b c e hl.eigenvalues_pos u hw
  simp only [mix_rotated hr.1] at s
  obtain ⟨σ,hσ⟩ := pick_perm (mix_stochastic (star V * hr.1.eigenvectorUnitary))
    hr.1.eigenvalues w
  exact ⟨σ,hσ.trans s⟩

theorem trace_spectrum {M : Mat ι} (h : M.IsHermitian) : tr M = ∑ i, h.eigenvalues i :=
  rotated_trace h.eigenvectorUnitary h.star_mul_self_mul_eq_diagonal

end
end UnitalOrders
