import MirrorSchur.Universal

/-! Block sums reindexed on initial segments. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def join (X : Mat (Fin m)) (Y : Mat (Fin n)) : Mat (Fin (m+n)) :=
  (fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem join_add (A B : Mat (Fin m)) (D E : Mat (Fin n)) :
    join A D + join B E = join (A+B) (D+E) := by
  unfold join
  have h := fromBlocks_add A (0 : Matrix (Fin m) (Fin n) ℂ) 0 D B 0 0 E
  simp only [add_zero] at h
  rw [← h]
  rfl

theorem join_mul (A B : Mat (Fin m)) (D E : Mat (Fin n)) :
    join A D * join B E = join (A*B) (D*E) := by
  simp only [join, submatrix_mul_equiv, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

theorem join_smul (A : Mat (Fin m)) (B : Mat (Fin n)) (x : ℂ) :
    x • join A B = join (x • A) (x • B) := by
  have h := fromBlocks_smul x A (0 : Matrix (Fin m) (Fin n) ℂ) 0 B
  simp only [smul_zero] at h
  unfold join
  rw [← h]
  rfl

theorem join_psd {A : Mat (Fin m)} {D : Mat (Fin n)} (a : A.PosSemidef) (d : D.PosSemidef) :
    (join A D).PosSemidef := by
  obtain ⟨X,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp a
  obtain ⟨Y,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp d
  apply PosSemidef.submatrix
  have h := posSemidef_conjTranspose_mul_self (fromBlocks X 0 0 Y)
  simpa only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using h

theorem det_join (A : Mat (Fin m)) (D : Mat (Fin n)) :
    (join A D).det = A.det * D.det := by
  rw [join, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem join_L (A B D : Mat (Fin m)) (E F H : Mat (Fin n)) :
    L (join A E) (join B F) (join D H) = join (L A B D) (L E F H) := by
  simp only [L, S, U, pow_succ _ 2, sq, join_add, join_mul, join_smul]

theorem join_R (A B D : Mat (Fin m)) (E F H : Mat (Fin n)) :
    R (join A E) (join B F) (join D H) = join (R A B D) (R E F H) := by
  simp only [R, S, T, sq, join_add, join_mul, join_smul]

end
end MirrorSchur
