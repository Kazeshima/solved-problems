import PauliPeriod.Cyclotomic
import PauliPeriod.Galois
import PauliPeriod.Blocks

/-! Literal periodicity removes the global scalar in the Galois action.
The resulting fixed-entry property passes to a control and all descendants. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {σ : RingAut ℂ} {m n p q : ℕ} {u : ℂ}

theorem extend_root (l : m ≤ n) (h : u^(2^m) = 1) : u^(2^n) = 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,pow_mul,h,one_pow]

theorem remove_scalar (odd : Odd q)
    (f : ∀ z : ℂ, z^(2^m) = 1 → σ z = z^q)
    (e : actMat σ A = u • A) (h : u^(2^m) = 1) : actMat (σ^(2^m)) A = A := by
  induction m generalizing σ u q with
  | zero =>
    simp only [pow_zero,pow_one] at h ⊢
    rw [e,h,one_smul]
  | succ m ih =>
    rw [pow_succ',pow_mul]
    have w : actMat (σ^2) A = u^(q+1) • A := by
      rw [sq,act_mul,e,act_smul,e,f _ h,smul_smul,pow_succ]
    apply ih (q := q*q) (odd.mul odd) _ w
    · obtain ⟨a,ha⟩ := odd
      rw [show q+1 = 2*(a+1) by omega,pow_mul,pow_right_comm (u^2),← pow_mul u,
        ← pow_succ',h,one_pow]
    · intro z hz
      have g := f z (extend_root (Nat.le_succ m) hz)
      rw [sq,aut_mul,g,map_pow,g,pow_mul]

def Stable (p : ℕ) (U : Unitary V) :=
  ∀ r : ℕ, p ≤ r → ∀ σ : RingAut ℂ, σ Complex.I = Complex.I →
    (∀ z : ℂ, z^(2^r) = 1 → σ z = z^5) → actMat (σ^(2^p)) U.val = U.val

variable {U W : Unitary V}

theorem Stable.mul (h : Stable p U) (t : Stable p W) : Stable p (U*W) := by
  intro r l σ hi f
  rw [val_mul,map_mul,h r l σ hi f,t r l σ hi f]

theorem Stable.inv (h : Stable p U) : Stable p U⁻¹ := by
  intro r l σ hi f
  apply (val_unit U).mul_right_cancel
  rw [val_cancel]
  conv_lhs => rhs; rw [← h r l σ hi f]
  rw [← map_mul,val_cancel,map_one]

theorem Stable.controlled (h : Stable p U) : Stable p (ctrl U) := by
  intro r l σ hi f
  have P (c : Bit) : actMat (σ^(2^p)) (if c = 0 then (1 : Unitary V) else U).val =
      (if c = 0 then (1 : Unitary V) else U).val := by
    split
    · exact map_one _
    · exact h r l σ hi f
  rw [ctrl_def,blockU_val]
  ext i j : 1
  simp only [act_entry,blockMat_entry,apply_ite _,map_zero]
  split
  · exact congrArg (fun M : Matrix V V ℂ => M i.2 j.2) (P i.1)
  · rfl

variable [AddCommGroup V] [Module Bit V]

omit [Module Bit V] in
theorem stable_pauli (p : ℕ) {P : Unitary V} (h : P ∈ Paulis V) : Stable p P :=
  fun _ _ _ hi _ => act_pauli (aut_fix hi _) h

theorem stable_period {k : ℕ} (h : Stage (Paulis _) (k+1) U)
    (e : U^(2^m) ∈ Paulis V) : Stable (k+m) U := by
  intro r l σ hi f
  obtain ⟨u,_,w⟩ := hierarchy_action hi h
  have v := act_pauli (aut_fix hi (2^k)) e
  rw [val_pow,map_pow,w,smul_pow] at v
  have c := scalar_multiple_eq ((val_unit U).pow _) v
  rw [pow_add,pow_mul]
  apply remove_scalar (q := 5^(2^k)) _ _ w c
  · exact (show Odd (5 : ℕ) by decide).pow
  · intro z hz
    rw [aut_iter,fifth_iter (f z (extend_root (by omega) hz))]

end
end PauliPeriod
