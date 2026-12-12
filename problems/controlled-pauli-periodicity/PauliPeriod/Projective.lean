import PauliPeriod.Representation

/-! Projective equality is used only when explicitly stated.
A phase never helps a permutation enter the Pauli group. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type}

def Proportional (A B : Matrix V V ℂ) := ∃ z : ℂ, z ≠ 0 ∧ A = z • B

variable {A B C D : Matrix V V ℂ}

theorem Proportional.refl (A : Matrix V V ℂ) : Proportional A A :=
  ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem Proportional.symm (e : Proportional A B) : Proportional B A := by
  obtain ⟨z,h,rfl⟩ := e
  exact ⟨z⁻¹, inv_ne_zero h, (inv_smul_smul₀ h _).symm⟩

theorem Proportional.trans (e : Proportional A B) (t : Proportional B C) :
    Proportional A C := by
  obtain ⟨z,h,rfl⟩ := e
  obtain ⟨w,u,rfl⟩ := t
  exact ⟨z*w,mul_ne_zero h u,(MulAction.mul_smul _ _ _).symm⟩

theorem Proportional.mul [Fintype V] (e : Proportional A B) (t : Proportional C D) :
    Proportional (A*C) (B*D) := by
  obtain ⟨z,h,rfl⟩ := e
  obtain ⟨w,u,rfl⟩ := t
  exact ⟨z*w,mul_ne_zero h u,by rw [Matrix.smul_mul,Matrix.mul_smul,MulAction.mul_smul]⟩

variable [Fintype V] [DecidableEq V] [AddCommGroup V]

def ProjectivePauli (U : Unitary V) :=
  ∃ P ∈ Paulis V, Proportional U.val P.val

def ProjectivePeriod (m : ℕ) (U : Unitary V) :=
  ProjectivePauli (U^(2^m)) ∧ ∀ t < m, ¬ ProjectivePauli (U^(2^t))

theorem pauli_projective {U : Unitary V} (h : U ∈ Paulis V) :
    ProjectivePauli U := ⟨U,h,Proportional.refl _⟩

theorem pure_projective (p : Equiv.Perm V) :
    ProjectivePauli (reprMon (Mon.pure p)) ↔ Mon.pure p ∈ pauli V := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,z,_,e⟩
    have u (x : V) : p x = a.p x := by
      by_contra v
      have l := congrArg (fun M : Matrix V V ℂ => M (p x) x) e
      simp [reprMon_val,Mon.entry,v] at l
    exact (pure_pauli _).mpr (by rw [Equiv.ext u]; exact ha.1)
  · intro h
    exact pauli_projective ⟨_,h,rfl⟩

theorem pure_projective_period {m : ℕ} {p : Equiv.Perm V}
    (h : Period (pauli _) m (Mon.pure p)) :
    ProjectivePeriod m (reprMon (Mon.pure p)) := by
  have t (r : ℕ) :
      ProjectivePauli ((reprMon (Mon.pure p))^r) ↔ (Mon.pure p)^r ∈ pauli V := by
    rw [← map_pow, ← map_pow, pure_projective]
  simp only [ProjectivePeriod,t]
  exact h

end
end PauliPeriod
