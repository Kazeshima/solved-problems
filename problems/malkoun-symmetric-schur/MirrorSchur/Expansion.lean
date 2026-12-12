import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! Expanding a determinant after a diagonal perturbation. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

def minor (M : Matrix ι ι R) (s : Finset ι) : Matrix s s R :=
  M.submatrix Subtype.val Subtype.val

private def pick (M : Matrix ι ι R) (d : ι → R) (s : Finset ι) : Matrix ι ι R :=
  s.piecewise M (diagonal d)

private theorem pick_det (M : Matrix ι ι R) (d : ι → R) (s : Finset ι) :
    (pick M d s).det = (minor M s).det * ∏ i ∈ sᶜ, d i := by
  let P := pick M d s
  have hon (i : ι) (hi : i ∈ s) (j : ι) : P i j = M i j := by
    simp [P, pick, Finset.piecewise, hi]
  have hoff (i : ι) (hi : i ∉ s) (j : ι) : P i j = diagonal d i j := by
    simp [P, pick, Finset.piecewise, hi]
  have e : P.toSquareBlockProp (fun i => i ∈ s) = minor M s := by
    ext i j
    exact hon i i.2 j
  have f : P.toSquareBlockProp (fun i => i ∉ s) =
      diagonal (fun i : {i // i ∉ s} => d i) := by
    ext i j
    change P i j = _
    simp only [hoff i i.2, diagonal_apply, Subtype.val_inj]
  have z : ∀ i, i ∉ s → ∀ j, j ∈ s → P i j = 0 := by
    intro i hi j hj
    rw [hoff i hi, diagonal_apply_ne d (show i ≠ j by rintro rfl; contradiction)]
  change P.det = _
  rw [P.twoBlockTriangular_det (fun i => i ∈ s) z, e, f, det_diagonal]
  rw [show (Subtype.fintype (fun i => i ∈ s)) = Finset.Subtype.fintype s from
    Subsingleton.elim _ _]
  refine congrArg ((minor M s).det * ·) ?_
  symm
  exact Finset.prod_subtype (p := fun i => i ∉ s) sᶜ (fun i => mem_compl) d

theorem det_add_diagonal (M : Matrix ι ι R) (d : ι → R) :
    (M + diagonal d).det = ∑ s : Finset ι, (minor M s).det * ∏ i ∈ sᶜ, d i := by
  calc
    _ = ∑ s : Finset ι, (pick M d s).det :=
        (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_add_univ M (diagonal d)
    _ = _ := sum_congr rfl fun s _ => pick_det M d s

end
end MirrorSchur
