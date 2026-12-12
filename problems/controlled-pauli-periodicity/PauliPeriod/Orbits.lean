import PauliPeriod.Eigenvalues
import PauliPeriod.Dyadic

/-! Spectral orbits under semilinear rescaling. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {z : ℂ}

def actMat (σ : RingAut ℂ) : Matrix V V ℂ →+* Matrix V V ℂ := σ.toRingHom.mapMatrix

theorem act_entry (σ : RingAut ℂ) (A : Matrix V V ℂ) (i j : V) :
    actMat σ A i j = σ (A i j) := rfl

theorem act_smul (σ : RingAut ℂ) (z : ℂ) (A : Matrix V V ℂ) :
    actMat σ (z • A) = σ z • actMat σ A := by
  ext i j : 1
  simp only [act_entry, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem act_scalar (σ : RingAut ℂ) (z : ℂ) :
    actMat σ (z • (1 : Matrix V V ℂ)) = σ z • 1 := by rw [act_smul, map_one]

theorem act_mul (σ τ : RingAut ℂ) (A : Matrix V V ℂ) :
    actMat (σ*τ) A = actMat σ (actMat τ A) := rfl

theorem act_one (A : Matrix V V ℂ) : actMat 1 A = A := rfl

theorem Eigen.act (e : Eigen A z) (σ : RingAut ℂ) : Eigen (actMat σ A) (σ z) := by
  unfold Eigen
  rw [← act_scalar, ← map_sub]
  change ((σ.toRingHom.mapMatrix (z • 1 - A)).det) = 0
  rw [← RingHom.map_det,e,map_zero]

theorem Eigen.rescale (e : Eigen A z) (c : ℂ) : Eigen (c • A) (c*z) := by
  unfold Eigen
  rw [MulAction.mul_smul, ← smul_sub, det_smul, e,mul_zero]

def sweep (σ : RingAut ℂ) (c z : ℂ) := c⁻¹ * σ z

variable {σ : RingAut ℂ} {c : ℂ}

theorem sweep_inj (nz : c ≠ 0) : Function.Injective (sweep σ c) :=
  fun _ _ h => σ.injective (mul_left_cancel₀ (inv_ne_zero nz) h)

theorem Eigen.swept (e : Eigen A z) (nz : c ≠ 0) (g : actMat σ A = c • A)
    (r : ℕ) : Eigen A ((PauliPeriod.sweep σ c)^[r] z) := by
  induction r with
  | zero => exact e
  | succ r ih =>
    have h := (ih.act σ).rescale c⁻¹
    rw [g, inv_smul_smul₀ nz] at h
    rw [Function.iterate_succ_apply']
    exact h

theorem Eigen.turn (e : Eigen A z) (nz : c ≠ 0) (g : actMat σ A = c • A) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card V ∧ Function.IsPeriodicPt (sweep σ c) r z := by
  classical
  let d := Fintype.card V
  have B : A.charpoly.roots.toFinset.card < (Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim A)))
  obtain ⟨i,hi,j,hj,diff,h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to B
    (f := fun n => (sweep σ c)^[n] z)
    (fun n _ => Multiset.mem_toFinset.mpr (eigen_roots.mp (e.swept nz g n)))
  simp only [Finset.mem_range] at hi hj
  wlog w : i < j generalizing i j
  · apply this j i <;> first | exact h.symm | omega
  refine ⟨j-i,by omega,by omega,?_⟩
  apply (sweep_inj (σ := σ) nz).iterate i
  change (sweep σ c)^[i] ((sweep σ c)^[j-i] z) = _
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le w.le]
  exact h.symm

theorem sweep_ratio (nz : c ≠ 0) (x y : ℂ) (r : ℕ) :
    (sweep σ c)^[r] x / (sweep σ c)^[r] y = σ^[r] (x/y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← ih, map_div₀]
    exact mul_div_mul_left _ _ (inv_ne_zero nz)

end
end PauliPeriod
