import PauliPeriod.Pauli

/-! The repeated-commutator obstruction, specialized to permutations.
See Anderson and Weippert, and Xu and Wang. -/

namespace PauliPeriod

variable {V : Type}

def blocks (p : Bit → Equiv.Perm V) : Equiv.Perm (Bit × V) where
  toFun x := (x.1,p x.1 x.2)
  invFun x := (x.1,(p x.1)⁻¹ x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem block_apply (p : Bit → Equiv.Perm V) (x : Bit × V) :
    blocks p x = (x.1,p x.1 x.2) := rfl

theorem block_inv (p : Bit → Equiv.Perm V) (x : Bit × V) :
    (blocks p)⁻¹ x = (x.1,(p x.1)⁻¹ x.2) := rfl

def control (p : Equiv.Perm V) := blocks (fun c => if c = 0 then 1 else p)
def balance (p : Equiv.Perm V) := blocks (fun c => if c = 0 then p⁻¹ else p)

theorem control_mul (p q : Equiv.Perm V) :
    control (p*q) = control p * control q := by
  ext ⟨c,x⟩ : 1
  rcases bit_cases c with rfl | rfl <;>
    simp [control, block_apply]

variable [AddCommGroup V] [Module Bit V]

theorem translate_inv (v : V) : (translate v)⁻¹ = translate v := rfl

theorem bracket_ctrl (p : Equiv.Perm V) :
    bracket (control p) (translate (1,0)) = balance p := by
  ext ⟨c,x⟩ : 1
  rcases bit_cases c with rfl | rfl <;>
    simp [bracket,translate_inv,translate_apply,control,balance,block_apply,block_inv]

theorem bracket_bal (p : Equiv.Perm V) :
    bracket (balance p) (translate (1,0)) = balance (p^2) := by
  ext ⟨c,x⟩ : 1
  rcases bit_cases c with rfl | rfl <;>
    simp [bracket,translate_inv,translate_apply,balance,block_apply,block_inv,sq]

theorem pure_bracket {k : ℕ} {p : Equiv.Perm V}
    (h : Stage (pauli _) (k+1) (Mon.pure p)) (v : V) :
    Stage (pauli _) k (Mon.pure (bracket p (translate v))) := by
  have g : Mon.pure (translate v) ∈ pauli V := (pure_pauli _).mpr ⟨v,fun _ => rfl⟩
  simpa only [bracket, map_mul, map_inv] using stage_bracket.mp h _ g

theorem bal_lower {k : ℕ} {p : Equiv.Perm V}
    (h : Stage (pauli _) k (Mon.pure (balance p))) : Translation (p^(2^k)) := by
  induction k generalizing p with
  | zero =>
    rw [stage_zero,pure_pauli] at h
    obtain ⟨⟨c,v⟩,e⟩ := h
    refine ⟨v, fun x => ?_⟩
    simpa [balance,block_apply] using congrArg Prod.snd (e (1,x))
  | succ k ih =>
    have g := pure_bracket h (1,0)
    rw [bracket_bal] at g
    rw [pow_succ',pow_mul]
    exact ih g

theorem control_lower {k : ℕ} {p : Equiv.Perm V}
    (h : Stage (pauli _) (k+1) (Mon.pure (control p))) : Translation (p^(2^k)) := by
  have u := pure_bracket h (1,0)
  rw [bracket_ctrl] at u
  exact bal_lower u

theorem control_translation (v : V) :
    Stage (pauli _) 1 (Mon.pure (control (translate v))) := by
  apply mon_clifford _ (aff_const _).toQuad
  have e : (fun x => (Mon.pure (control (translate v))).p x) =
      fun x : Bit × V => (x.1,x.2+x.1 • v) := by
    funext ⟨c,x⟩
    rcases bit_cases c with rfl | rfl <;> simp [control,block_apply,translate_apply]
  rw [e]
  apply aff_additive
  rintro ⟨c,x⟩ ⟨d,y⟩
  simp only [Prod.mk_add_mk, add_smul, Prod.mk.injEq, true_and]
  abel

theorem control_lower_translate {k : ℕ} {p : Equiv.Perm V}
    (h : Stage (pauli _) (k+1) (Mon.pure (control p))) (v : V) :
    Translation ((p * translate v)^(2^k)) := by
  apply control_lower
  rw [control_mul, map_mul]
  exact h.right_clifford (control_translation _)

end PauliPeriod
