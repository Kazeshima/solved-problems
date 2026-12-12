import PauliPeriod.Cyclotomic
import PauliPeriod.Galois
import PauliPeriod.Ratio

/-! The projective period at level k is at most n+k.
In fact the indicated power is already scalar. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {k n m : ℕ} {U : Unitary V}

theorem ProjectivePauli.square (t : ProjectivePauli U) :
    ∃ a : ℂ, a ≠ 0 ∧ U.val^2 = a • 1 := by
  obtain ⟨P,h,c,nc,e⟩ := t
  obtain ⟨z,hz,g⟩ := pauli_square h
  have nz : z ≠ 0 := by
    rintro rfl
    simp at hz
  exact ⟨c^2*z,mul_ne_zero (pow_ne_zero _ nc) nz,by rw [e,smul_pow,g,smul_smul]⟩

theorem scalar_power (d : Fintype.card V ≤ 2^n) (l : 2 ≤ k)
    (h : Level (Paulis _) k U) (t : ProjectivePauli (U^(2^m))) :
    ∃ b : ℂ, b ≠ 0 ∧ (U^(2^(n+k))).val = b • 1 := by
  obtain ⟨a,na,e⟩ := t.square
  rw [val_pow,← pow_mul,← pow_succ] at e
  obtain ⟨σ,hi,g⟩ := fifth_action (m+1)
  have w : Stage (Paulis _) (k-2+1) U := by
    rw [show k-2+1 = k-1 by omega]
    exact h.2
  obtain ⟨c,nz,v⟩ := hierarchy_action hi w
  rw [val_pow,show n+k = k-2+n+2 by omega]
  exact spectral_power d nz v g na e

theorem projective_upper (d : Fintype.card V ≤ 2^n) (l : 2 ≤ k)
    (h : Level (Paulis _) k U) (t : ProjectivePeriod m U) : m ≤ n+k := by
  by_contra! a
  exact t.2 _ a ⟨1, (Paulis V).one_mem, scalar_power d l h t.1⟩

end
end PauliPeriod
