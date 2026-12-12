import PauliPeriod.PeriodOne
import PauliPeriod.Idle

/-! Exact higher input levels via disjoint controlled-NOT factors. -/

namespace PauliPeriod

noncomputable section

def Seed (k : ℕ) : Prop :=
  ∃ (V ι : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : AddCommGroup V)
    (_ : Module Bit V) (D : Flag V ι) (p : Equiv.Perm V),
    Fintype.card V = 2^k ∧ D.Tri p ∧ p^2 = 1 ∧ ExactLevel (pauli _) k (Mon.pure p)

def bitFlag : Flag Bit Unit where
  size := 1
  rank _ := 0
  bound _ := Nat.zero_lt_succ _
  bit _ x := x
  add _ _ _ := rfl
  sep _ _ e := e ()

variable {V W ι κ : Type}

theorem control_one (V : Type) : control (1 : Equiv.Perm V) = 1 := by
  ext x : 1
  simp [control,block_apply]

theorem control_square {p : Equiv.Perm V} (h : p^2 = 1) :
    (control p)^2 = 1 := by
  rw [sq,← control_mul,← sq,h,control_one]

theorem cnot_seed : Seed 2 := by
  let p := translate (1 : Bit)
  have t : bitFlag.Tri p := by
    intro i x y _
    change (x+1)+x = (y+1)+y
    rw [add_right_comm,cancel,zero_add,add_right_comm,cancel,zero_add]
  have s : p^2 = 1 := by
    rw [sq]
    exact (by simpa only [translate_inv,p] using inv_mul_cancel p)
  refine ⟨Bit × Bit,Option Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    bitFlag.prepend,control p,?_,t.controlled,control_square s,?_⟩
  · rw [Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card _,sq]
  · simp only [ExactLevel,level_succ,stage_zero,pure_pauli]
    refine ⟨control_translation _,?_⟩
    rintro ⟨⟨a,b⟩,h⟩
    have e := congrArg Prod.snd (h (0,0))
    have u := congrArg Prod.snd (h (1,0))
    simp [p,control,block_apply,translate_apply] at e u
    exact one_ne_zero (u.trans e.symm)

theorem higher_seed (k : ℕ) : Seed (k+2) := by
  induction k with
  | zero => exact cnot_seed
  | succ k ih =>
    obtain ⟨V,ι,_,_,_,_,D,p,d,l,e,a⟩ := ih
    refine ⟨Bit × V,Option ι,inferInstance,inferInstance,inferInstance,inferInstance,
      D.prepend,control p,?_,l.controlled,control_square e,?_⟩
    · rw [Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card _,d,pow_succ' _ (k+2)]
    · have h : (reprMon (Mon.pure p))^2 ∈ Paulis V := by
        rw [← map_pow,← map_pow,e,map_one,map_one]
        exact (Paulis _).one_mem
      have u := exact_controlled_square (exact_unitary.mpr a) h
      rw [ctrl_pure,exact_unitary] at u
      exact u

end
end PauliPeriod
