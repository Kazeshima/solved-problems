import MirrorSchur.Join

/-! Embedding the sharp examples in larger dimensions. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem series_join (A : Mat (Fin m)) (B : Mat (Fin n)) :
    series (join A B) = series A * series B := by
  let f := (finSumFinEquiv (m := m) (n := n)).symm
  let a := (X : ℂ[X]) • C.mapMatrix A + 1
  let b := (X : ℂ[X]) • C.mapMatrix B + 1
  have p : (X : ℂ[X]) • C.mapMatrix (join A B) + 1 =
      (fromBlocks a 0 0 b).submatrix f f := by
    have e : (X : ℂ[X]) • C.mapMatrix (fromBlocks A 0 0 B) + 1 = fromBlocks a 0 0 b := by
      conv_lhs => rw [← fromBlocks_one (l := Fin m) (m := Fin n)]
      simp only [a, b, RingHom.mapMatrix_apply, fromBlocks_map, Matrix.map_zero _ (map_zero _),
        fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]
    rw [← e]
    change (X : ℂ[X]) • ((fromBlocks A 0 0 B).submatrix f f).map C + 1 = _
    rw [← submatrix_map, ← submatrix_one_equiv f]
    rfl
  rw [series, p, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  rfl

theorem e_pad (A : Mat (Fin m)) (n : ℕ) :
    e (join A (0 : Mat (Fin n))) m = A.det.re := by
  have h : series (0 : Mat (Fin n)) = 1 := by simp [series]
  have h' : e A m = A.det.re := by simpa using e_top A
  rw [← h', e, e, series_join, h, mul_one]

theorem pad {A B D : Mat (Fin m)} (n : ℕ) :
    let Z : Mat (Fin n) := 0
    e (L (join A Z) (join B Z) (join D Z)) m = (L A B D).det.re ∧
    e (R (join A Z) (join B Z) (join D Z)) m = (R A B D).det.re := by
  dsimp only
  rw [join_L, join_R, show L (0 : Mat (Fin n)) 0 0 = 0 by simp [L, S, U],
    show R (0 : Mat (Fin n)) 0 0 = 0 by simp [R, S, T], e_pad, e_pad]
  exact ⟨rfl,rfl⟩

end
end MirrorSchur
