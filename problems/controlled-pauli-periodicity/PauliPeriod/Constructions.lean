import PauliPeriod.Jumps
import PauliPeriod.Blocks
import PauliPeriod.Projective

/-! Explicit existence theorems in the full unitary Clifford hierarchy. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

structure Witness (U : Unitary V) (n m r : ℕ) : Prop where
  dimension : Fintype.card V = 2^n
  target : ExactLevel (Paulis _) 3 U
  period : Period (Paulis _) m U
  projective : ProjectivePeriod m U
  controlled : ∃ k, r ≤ k ∧ ExactLevel (Paulis _) k (ctrl U)

theorem Jump.witness {p : Equiv.Perm V} {n m r : ℕ} (e : Jump p m r)
    (d : Fintype.card V = 2^n) : Witness (reprMon (Mon.pure p)) n m r := by
  refine ⟨d,exact_unitary.mpr e.target,period_unitary.mpr e.period,
    pure_projective_period e.period,?_⟩
  obtain ⟨k,l,v⟩ := e.controlled
  rw [ctrl_pure]
  exact ⟨k,l,exact_unitary.mpr v⟩

theorem reg_card (m : ℕ) : Fintype.card (Reg m) = 2^(3*m+1) := by
  simp only [Reg, Wire, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Bit, ZMod.card]
  congr 1
  omega

theorem linear_period {m : ℕ} (h : 2 ≤ m) :
    Witness (reprMon (Mon.pure (mainGate m))) (6*m+2) (1+height m+m) (1+height m+m+2) := by
  apply (main_jump h).witness
  rw [Fintype.card_prod, reg_card, ← pow_add]
  congr 1
  omega

set_option synthInstance.maxSize 4096 in
theorem fixed_three (m : ℕ) :
    Witness (reprMon (Mon.pure (switch (f (m := m)))))
      (24*m+9) 3 (1+height m+m+5) := by
  apply (switch_jump m).witness
  have b : Fintype.card Bit = 2^1 := by rw [pow_one]; exact ZMod.card _
  simp only [Box, Bank, Fintype.card_prod, reg_card, b, ← pow_add]
  congr 1
  omega

theorem fixed_two (r : ℕ) :
    Witness (reprMon (Mon.pure (selectGate (halves (conveyor (2^r))))))
      (4*2^r+5) 2 (r+5) := by
  apply (belt_jump r).witness
  have b : Fintype.card Bit = 2^1 := by rw [pow_one]; exact ZMod.card _
  simp only [Line, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, b, ← pow_add, ← pow_mul]
  congr 1
  omega

end
end PauliPeriod
