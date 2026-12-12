import Fracton.Grid
import Mathlib.Data.Matrix.Kronecker

/-! The two transverse difference matrices, with explicit partial inverses. -/

noncomputable section
namespace Fracton
open scoped Kronecker

variable {m k : ℕ}

def shift (i : Fin (m+1)) : Fin (m+1) :=
  if h : i.val+1 < m+1 then ⟨i.val+1,h⟩ else 0

def diff (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of (fun i j => (if i = j then 1 else 0) - (if shift i = j then 1 else 0))

def tails (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of (fun i j => if i ≤ j then 1 else 0)

def interior (m : ℕ) : Finset (Fin (m+1)) := Finset.univ.erase (Fin.last m)

@[simp] theorem interior_card (m : ℕ) : (interior m).card = m := by
  rw [interior,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem difference_apply {V : Type} [AddCommGroup V] [Module ℂ V] (f : Fin (m+1) → V)
    (i : Fin (m+1)) : ∑ j, diff m i j • f j = f i - f (shift i) := by
  simp [diff,sub_smul,ite_smul,Finset.sum_sub_distrib]

theorem partial_inverse {i : Fin (m+1)} (hi : i ∈ interior m) (j : Fin (m+1)) :
    (diff m * tails m) i j = if i = j then 1 else 0 := by
  have he : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
  have hl : i.val + 1 < m + 1 := by
    rw [Fin.ne_iff_vne] at he
    simp only [Fin.val_last] at he
    omega
  rw [Matrix.mul_apply]
  have h := difference_apply (fun x => tails m x j) i
  simp only [smul_eq_mul] at h
  rw [h]
  simp only [tails,Matrix.of_apply,shift,dif_pos hl,Fin.le_def]
  split_ifs <;> first | omega | norm_num

theorem square_dual (m : ℕ) : DualOn (diff m) (tails m) (interior m) := by
  constructor
  · intro i hi
    simp [partial_inverse hi]
  · intro i hi j _ he
    simp [partial_inverse hi,he]

theorem cubic_dual (m k : ℕ) :
    DualOn (diff m ⊗ₖ diff k) (tails m ⊗ₖ tails k) (interior m ×ˢ interior k) := by
  constructor
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    rw [← Matrix.mul_kronecker_mul,Matrix.kronecker_apply,
      partial_inverse hi,partial_inverse hj]
    simp
  · rintro ⟨i,j⟩ h ⟨u,v⟩ _ e
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    rw [← Matrix.mul_kronecker_mul,Matrix.kronecker_apply,
      partial_inverse hi,partial_inverse hj]
    by_cases h : i = u
    · have h' : j ≠ v := fun f => e (Prod.ext h f)
      simp [h']
    · simp [h]

theorem mixed_difference_apply {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Fin (m+1) × Fin (k+1) → V) (i : Fin (m+1)) (j : Fin (k+1)) :
    ∑ p, (diff m ⊗ₖ diff k) (i,j) p • f p =
      f (i,j) - f (shift i,j) - f (i,shift j) + f (shift i,shift j) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,mul_smul,← Finset.smul_sum]
  have h (u : Fin (m+1)) : ∑ v, diff k j v • f (u,v) = f (u,j) - f (u,shift j) :=
    difference_apply (fun v => f (u,v)) j
  simp only [h]
  rw [difference_apply (fun u => f (u,j)-f (u,shift j)) i]
  abel

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem row_periodic (c d : Fin (n+1) → Op V) :
    row c d = ∑ i, d i * c (shift i) * c i := by
  have he (i : Fin n) : shift i.castSucc = i.succ := by
    unfold shift
    rw [dif_pos (by simp)]
    rfl
  have hl : shift (Fin.last n) = 0 := by simp [shift]
  rw [Fin.sum_univ_castSucc]
  simp only [he,hl,row,openSum]

theorem square_edge (F : Frame V (Fin (m+1)) n) (x : Fin (n+1)) (i : Fin (m+1)) :
    F.edge (diff m) x i = (F.D x i).c - (F.D x (shift i)).c :=
  difference_apply (fun j => (F.D x j).c) i

theorem cubic_edge (F : Frame V (Fin (m+1) × Fin (k+1)) n) (x : Fin (n+1))
    (i : Fin (m+1)) (j : Fin (k+1)) :
    F.edge (diff m ⊗ₖ diff k) x (i,j) =
      (F.D x (i,j)).c - (F.D x (shift i,j)).c -
      (F.D x (i,shift j)).c + (F.D x (shift i,shift j)).c :=
  mixed_difference_apply (fun p => (F.D x p).c) i j

end Fracton
