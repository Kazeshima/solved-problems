import PauliPeriod.Certificates
import PauliPeriod.Levels
import PauliPeriod.Alternate
import PauliPeriod.BeltDegree

/-! The three controlled jumps as monomial unitaries.
All lower bounds here refer to actual finite levels. -/

namespace PauliPeriod

theorem exact_at_least {G : Type} [Group G] {P : Subgroup G} {g : G} {r : ℕ}
    (h : ∃ k, Level P k g) (e : ¬ Level P r g) :
    ∃ k, r+1 ≤ k ∧ ExactLevel P k g := by
  classical
  have v := Nat.find_spec h
  have l := v.1
  refine ⟨Nat.find h, Nat.lt_of_not_ge (fun a => e (v.mono a)),v, ?_⟩
  exact Nat.find_min h (by omega)

variable {V : Type} [AddCommGroup V] [Module Bit V]

structure Jump (p : Equiv.Perm V) (m r : ℕ) : Prop where
  target : ExactLevel (pauli _) 3 (Mon.pure p)
  period : Period (pauli _) m (Mon.pure p)
  controlled : ∃ k, r ≤ k ∧ ExactLevel (pauli _) k (Mon.pure (control p))

theorem main_jump {m : ℕ} (h : 2 ≤ m) :
    Jump (mainGate m) (1+height m+m) (1+height m+m+2) := by
  refine ⟨exact_main h,period_main m,exact_at_least (main_member m) ?_⟩
  rw [show 1+height m+m+1 = height m+m+1+1 by omega,level_succ]
  intro e
  have a := (pure_pauli _).mpr (control_lower e)
  rw [map_pow] at a
  exact (period_main m).2 _ (by omega) a

theorem switch_jump (m : ℕ) :
    Jump (switch (f (m := m))) 3 (1+height m+m+5) := by
  refine ⟨exact_switch (quad_f m),period_switch _,exact_at_least (switch_member m) ?_⟩
  rw [show 1+height m+m+4 = 2+height m+m+1+1+1 by omega,level_succ,switch_select]
  intro e
  exact pipeline_nonconstant m (control_lower_translate e (1,0,0))

theorem belt_jump (r : ℕ) :
    Jump (selectGate (halves (conveyor (2^r)))) 2 (r+5) := by
  refine ⟨exact_halves _,period_halves _,exact_at_least (belt_member _) ?_⟩
  rw [level_succ]
  intro e
  exact belt_nonconstant r (control_lower_translate e (1,0,0))

end PauliPeriod
