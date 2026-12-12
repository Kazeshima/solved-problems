import PauliPeriod.Boost

/-! No dimension-free bound when k ≥ 3 and m ≥ 2, even with exact
input level k and both conventions for the period agreeing. -/

namespace PauliPeriod

noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {p : Equiv.Perm V} {D : Flag V ι}

theorem extend_family {n m r : ℕ} (a : ExactLevel (pauli _) 3 (Mon.pure p)) (t : D.Tri p)
    (b : Period (pauli _) m (Mon.pure p)) (l : 0 < m)
    (h : Fintype.card V = 2^n)
    (d : V) (w : ¬ Translation ((p * translate d)^(2^r))) (k s : ℕ) :
    Realized (n+s+(k+3)) (k+3) m (r+3) := by
  have j := idle_jump a t b d w s
  refine boost j.target (t.join (Flag.tri_one (idleFlag s))) j.period l
    (idle_card_prod h s) (d,0) ?_
  rw [idle,show translate (d,(0 : Idle s)) = joinPerm (translate d) (translate 0) from rfl,
    join_mul,join_pow,translate_iff]
  exact fun e => w e.1

theorem exact_two (r k s : ℕ) :
    Realized (4*2^r+5+s+(k+3)) (k+3) 2 (r+5) := by
  have t := Flag.tri_select (lower_belt (2^r)).short
  exact extend_family (exact_halves _) t (period_halves _) (by decide)
    (fixed_two r).dimension (1,0,0) (belt_nonconstant r) k s

set_option synthInstance.maxSize 8192 in
theorem exact_any (m r k s : ℕ) (l : 2 ≤ r) :
    Realized (24*m+10+2^r+s+(k+3)) (k+3) (r+1) (1+height m+m+5) := by
  let d : Box (Reg m) := (1,0,0)
  have e : ¬ Translation ((adjusted m r * translate (d,0))^(2^(2+height m+m+1))) := by
    rw [show translate (d,(0 : Line (2^r))) = joinPerm (translate d) (translate 0) from rfl,
      adjusted,join_mul,join_pow,translate_iff]
    exact fun h => pipeline_nonconstant m h.1
  have t := (Flag.tri_select (lower_f m).long).join (jordan_tri (2^r))
  have J := adjusted_jump m r l
  rw [show 1+height m+m+5 = 2+height m+m+1+3 by omega]
  exact extend_family J.target t J.period (by omega) (fixed_any m r l).dimension (d,0) e k s

theorem exact_linear (m k s : ℕ) (l : 2 ≤ m) :
    Realized (6*m+2+s+(k+3)) (k+3) (1+height m+m) (1+height m+m+2) := by
  have e : ¬ Translation ((mainGate m * translate 0)^(2^(height m+m))) := by
    have q := (period_main m).2 (height m+m) (by omega)
    rw [← map_pow,pure_pauli] at q
    have t : translate (0 : Counter m) = 1 := Equiv.ext (fun x => add_zero x)
    rw [t,mul_one]
    exact q
  rw [show 1+height m+m+2 = height m+m+3 by omega]
  exact extend_family (exact_main l) (lower_f m).paired (period_main m) (by omega)
    (linear_period l).dimension 0 e k s

theorem Realized.lower {n k m r t : ℕ} (h : Realized n k m r) (l : t ≤ r) :
    Realized n k m t := by
  obtain ⟨V,_,_,_,_,p,d,a,b,e,j,u,f⟩ := h
  exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,p,d,a,b,e,j,l.trans u,f⟩

theorem unbounded {k m : ℕ} (h : 3 ≤ k) (t : 2 ≤ m) (r : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, Realized n k m r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3]
  by_cases e : m = 2
  · subst m
    refine ⟨4*2^r+5+(a+3),fun n l => ?_⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [add_right_comm]
    exact (exact_two r a s).lower (by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  rw [Nat.add_comm 1 b]
  refine ⟨24*r+10+2^b+(a+3),fun n l => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_right_comm]
  exact (exact_any r b a s (by omega)).lower (by omega)

end
end PauliPeriod
