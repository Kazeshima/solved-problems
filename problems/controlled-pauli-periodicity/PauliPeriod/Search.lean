import PauliPeriod.Readout
import PauliPeriod.Clifford

/-! A finite formula for the attainable levels. All gate candidates
are explicit cyclotomic matrices. The formal theorem proves correctness
of the formula over ℂ. It does not implement a cyclotomic arithmetic engine. -/

namespace PauliPeriod

noncomputable section

open Matrix

def alphabet (n k m : ℕ) := 2^(k+m+(n+1)+2)
abbrev Codes (V : Type) [Fintype V] (n k m : ℕ) :=
  Table (Bit × V) (alphabet n k m)

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {n k m j : ℕ} {U : Unitary V}

def Hit (k m j : ℕ) (U : Unitary V) :=
  Level (Paulis _) (k+2) U ∧ Period (Paulis _) m U ∧ ExactLevel (Paulis _) j (ctrl U)

def candidate (T : Codes V n k m) := recover (decode T)

def Pass (j : ℕ) (T : Codes V n k m) :=
  ∃ h : candidate T ∈ Unitary V, Hit k m j (⟨candidate T,h⟩ : Unitary V)

def limit (d n k m : ℕ) := cutoff (2*d) (n+1) (k+m) + 1

def answers (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (n k m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (limit (Fintype.card V) n k m + 1)).filter
    (fun j => ∃ T : Codes V n k m, Pass j T)

theorem Hit.encode (d : Fintype.card V ≤ 2^n) (h : Hit k m j U) :
    ∃ T : Codes V n k m, candidate T = U.val := by
  have t := (stable_period (k := k) h.1.2 h.2.1.1).controlled.regular
  have e : Fintype.card (Bit × V) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card _,pow_succ']
    exact Nat.mul_le_mul_left _ d
  have a : Stage (Paulis _) ((j-1)+1) (ctrl U) := h.2.2.1.2.step
  obtain ⟨T,u⟩ := ptm_coded a t e
  exact ⟨T,by rw [candidate,← u,recover_ctrl]⟩

theorem Hit.bound (d : Fintype.card V ≤ 2^n) (h : Hit k m j U) :
    j ≤ limit (Fintype.card V) n k m := by
  have e := (controlled_test (k := k) d h.1.2 h.2.1.1).mp ⟨j,h.2.2.1⟩
  apply Nat.le_of_not_gt
  intro t
  exact h.2.2.2 (e.mono (Nat.le_sub_one_of_lt t))

theorem mem_answers (d : Fintype.card V ≤ 2^n) :
    j ∈ answers V n k m ↔ ∃ U : Unitary V, Hit k m j U := by
  classical
  rw [answers,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨_,T,h,t⟩
    exact ⟨_,t⟩
  · rintro ⟨U,h⟩
    obtain ⟨T,t⟩ := h.encode d
    have g : candidate T ∈ Unitary V := t.symm ▸ U.property
    have e : (⟨candidate T,g⟩ : Unitary V) = U := Subtype.ext t
    exact ⟨Nat.lt_succ_of_le (h.bound d),T,g,e.symm ▸ h⟩

end
end PauliPeriod
