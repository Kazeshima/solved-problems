import PauliPeriod.Tables

/-! Any downward chain of distinct non-Pauli levels needs a distinct
transfer matrix at every step. This gives a finite membership test. -/

namespace PauliPeriod

noncomputable section

def Strict {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
    (k : ℕ) (U : Unitary V) :=
  Stage (Paulis _) (k+1) U ∧ ¬ Stage (Paulis _) k U

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {U W : Unitary V} {k n p j : ℕ}

omit [Module Bit V] in
theorem Strict.below (h : Strict k U) (s : Regular p U) (e : j ≤ k) :
    ∃ W : Unitary V, Strict j W ∧ Regular p W := by
  induction k generalizing U with
  | zero =>
    rw [Nat.eq_zero_of_le_zero e]
    exact ⟨U,h,s⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le e with rfl|l
    · exact ⟨U,h,s⟩
    have u := h.2
    rw [stage_succ] at u
    push_neg at u
    obtain ⟨P,hP,a⟩ := u
    exact ih ⟨stage_succ.mp h.1 P hP,a⟩ ((s.mul (regular_pauli _ hP)).mul s.inv)
      (Nat.le_of_lt_succ l)

theorem Strict.distinct (h : Strict k U) (t : Strict j W)
    (e : ptm U = ptm W) : k = j := by
  have v := ptm_rigid e
  rcases lt_trichotomy k j with l|l|l
  · exact False.elim (t.2 ((v.same_stage.mp h.1).mono l))
  · exact l
  · exact False.elim (h.2 ((v.same_stage.mpr t.1).mono l))

def cutoff (d n p : ℕ) := (2^(p+n+2))^(d^5)

theorem Strict.bound (h : Strict k U) (s : Regular p U) (d : Fintype.card V ≤ 2^n) :
    k+1 ≤ cutoff (Fintype.card V) n p := by
  classical
  have b (i : Fin (k+1)) := h.below s (Nat.le_of_lt_succ i.isLt)
  let A (i : Fin (k+1)) := Classical.choose (b i)
  have e (i : Fin (k+1)) : Strict i.val (A i) ∧ Regular p (A i) := Classical.choose_spec (b i)
  have f (i : Fin (k+1)) := ptm_coded (e i).1.1 (e i).2 d
  let T (i : Fin (k+1)) := Classical.choose (f i)
  have u : Function.Injective T := by
    intro i j w
    have E : ptm (A i) = decode (T i) := Classical.choose_spec (f i)
    have F : ptm (A j) = decode (T j) := Classical.choose_spec (f j)
    exact Fin.ext ((e i).1.distinct (e j).1 (by rw [E,F,w]))
  have y := Fintype.card_le_of_injective _ u
  rw [Fintype.card_fin,table_card] at y
  exact y

theorem finite_test (s : Regular p U) (d : Fintype.card V ≤ 2^n) :
    (∃ k, Level (Paulis _) k U) ↔ Level (Paulis _) (cutoff (Fintype.card V) n p + 1) U := by
  refine ⟨fun h => ?_,fun h => ⟨_,h⟩⟩
  classical
  have t := Nat.find_spec h
  have u := t.1
  apply t.mono
  by_cases a : Nat.find h ≤ 1
  · omega
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Nat.find h by omega)
  rw [add_comm] at e
  have w : Strict r U := by
    refine ⟨by rw [e,level_succ] at t; exact t,?_⟩
    intro y
    exact Nat.find_min h (show r+1 < Nat.find h by omega) (level_succ.mpr y)
  have b := w.bound s d
  omega

theorem controlled_test {m : ℕ} (d : Fintype.card V ≤ 2^n)
    (h : Stage (Paulis _) (k+1) U) (e : U^(2^m) ∈ Paulis V) :
    (∃ t, Level (Paulis _) t (ctrl U)) ↔
      Level (Paulis _) (cutoff (2*Fintype.card V) (n+1) (k+m)+1) (ctrl U) := by
  have c : Fintype.card (Bit × V) = 2*Fintype.card V := by
    rw [Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card _]
  have w : Fintype.card (Bit × V) ≤ 2^(n+1) := by
    rw [c,pow_succ']
    exact Nat.mul_le_mul_left _ d
  rw [← c]
  exact finite_test (stable_period h e).controlled.regular w

end
end PauliPeriod
