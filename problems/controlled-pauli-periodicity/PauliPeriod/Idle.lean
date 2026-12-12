import PauliPeriod.Adjusted

/-! Idle wires let the dimension vary by one at a time. -/

namespace PauliPeriod

noncomputable section

abbrev Idle (s : ℕ) := Fin s → Bit

def idleFlag (s : ℕ) : Flag (Idle s) (Fin s) where
  size := s
  rank i := i.val
  bound i := i.isLt
  bit i x := x i
  add _ _ _ := rfl
  sep _ _ e := funext e

theorem idle_card (s : ℕ) : Fintype.card (Idle s) = 2^s := by
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card _]

variable {V ι : Type} [AddCommGroup V] [Module Bit V]
variable {p : Equiv.Perm V} {D : Flag V ι}

def idle (s : ℕ) (p : Equiv.Perm V) := joinPerm p (1 : Equiv.Perm (Idle s))

omit [Module Bit V] in
theorem idle_period (s m : ℕ) :
    Period (pauli _) m (Mon.pure (idle s p)) ↔ Period (pauli _) m (Mon.pure p) := by
  have t (r : ℕ) : (Mon.pure (idle s p))^r ∈ pauli _ ↔ (Mon.pure p)^r ∈ pauli _ := by
    rw [← map_pow,← map_pow,pure_pauli,pure_pauli,idle,join_pow,one_pow,translate_iff]
    exact and_iff_left (translation_one _)
  simp only [Period,t]

theorem idle_jump [Finite V] {m r : ℕ} (a : ExactLevel (pauli _) 3 (Mon.pure p))
    (u : D.Tri p) (e : Period (pauli _) m (Mon.pure p)) (d : V)
    (w : ¬ Translation ((p * translate d)^(2^r))) (s : ℕ) :
    Jump (idle s p) m (r+3) :=
  jump_join a (pauli_up ((pure_pauli _).mpr (translation_one _))) u
    (Flag.tri_one (idleFlag s)) ((idle_period _ _).mpr e) d w

omit [AddCommGroup V] [Module Bit V] in
theorem idle_card_prod [Fintype V] {n : ℕ} (h : Fintype.card V = 2^n) (s : ℕ) :
    Fintype.card (V × Idle s) = 2^(n+s) := by
  rw [Fintype.card_prod,h,idle_card,pow_add]

theorem linear_all_aux {m : ℕ} (h : 2 ≤ m) (s : ℕ) :
    Witness (reprMon (Mon.pure (idle s (mainGate m))))
      (6*m+2+s) (1+height m+m) (1+height m+m+2) := by
  have e : ¬ Translation ((mainGate m * translate 0)^(2^(height m+m))) := by
    have q := (period_main m).2 (height m+m) (by omega)
    rw [← map_pow,pure_pauli] at q
    have t : translate (0 : Counter m) = 1 := Equiv.ext (fun x => add_zero x)
    rw [t,mul_one]
    exact q
  rw [show 1+height m+m+2 = height m+m+3 by omega]
  exact (idle_jump (exact_main h) (lower_f m).paired (period_main m) 0 e s).witness
    (idle_card_prod (linear_period h).dimension s)

theorem linear_all {n : ℕ} (l : 14 ≤ n) :
    let m := (n-2)/6
    Witness (reprMon (Mon.pure (idle ((n-2)%6) (mainGate m))))
      n (1+height m+m) (1+height m+m+2) := by
  have e := linear_all_aux (m := (n-2)/6) (by omega) ((n-2)%6)
  rwa [show 6*((n-2)/6)+2+(n-2)%6 = n by omega] at e

set_option synthInstance.maxSize 8192 in
theorem padded_two (r s : ℕ) :
    Witness (reprMon (Mon.pure (idle s (selectGate (halves (conveyor (2^r)))))))
      (4*2^r+5+s) 2 (r+5) := by
  have t := Flag.tri_select (lower_belt (2^r)).short
  exact (idle_jump (exact_halves _) t (period_halves _) (1,0,0) (belt_nonconstant r) s).witness
    (idle_card_prod (fixed_two r).dimension s)

set_option synthInstance.maxSize 8192 in
theorem padded_any (m r s : ℕ) (l : 2 ≤ r) :
    Witness (reprMon (Mon.pure (idle s (adjusted m r))))
      (24*m+10+2^r+s) (r+1) (1+height m+m+5) := by
  let d : Box (Reg m) := (1,0,0)
  have e : ¬ Translation ((adjusted m r * translate (d,0))^(2^(2+height m+m+1))) := by
    rw [show translate (d,(0 : Line (2^r))) = joinPerm (translate d) (translate 0) from rfl,
      adjusted,join_mul,join_pow,translate_iff]
    exact fun h => pipeline_nonconstant m h.1
  have t := (Flag.tri_select (lower_f m).long).join (jordan_tri (2^r))
  have J := adjusted_jump m r l
  rw [show 1+height m+m+5 = 2+height m+m+1+3 by omega]
  exact (idle_jump J.target t J.period (d,0) e s).witness
    (idle_card_prod (fixed_any m r l).dimension s)

end
end PauliPeriod
