import PauliPeriod.Transport
import PauliPeriod.Unbounded

/-! The numerical maximum on the standard n-qubit register. -/

namespace PauliPeriod

noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
  [Fintype W] [DecidableEq W] [AddCommGroup W] [Module Bit W]
  {n k m j : ℕ}

theorem answers_congr (d : Fintype.card V ≤ 2^n) (g : Fintype.card V = Fintype.card W) :
    answers V n k m = answers W n k m := by
  obtain ⟨e⟩ := coords g
  have t : Fintype.card W ≤ 2^n := g.symm.trans_le d
  ext j
  rw [mem_answers d,mem_answers (V := W) t]
  exact ⟨fun ⟨U,h⟩ => ⟨_,(hit_relabel e).mpr h⟩,
    fun ⟨U,h⟩ => ⟨_,(hit_relabel e.symm).mpr h⟩⟩

theorem optimum_congr (d : Fintype.card V ≤ 2^n) (g : Fintype.card V = Fintype.card W) :
    optimum V n k m = optimum W n k m := by
  simp only [optimum,answers_congr d g]

def L (n k m : ℕ) := optimum (Idle n) n (k-2) m

theorem L_spec (h : 2 ≤ k) :
    (∃ U : Unitary (Idle n), Level (Paulis _) k U ∧ Period (Paulis _) m U ∧
      ExactLevel (Paulis _) (L n k m) (ctrl U)) ∧
      ∀ j (U : Unitary (Idle n)), Level (Paulis _) k U → Period (Paulis _) m U →
        ExactLevel (Paulis _) j (ctrl U) → j ≤ L n k m := by
  have t := optimum_spec (k := k-2) (m := m) (idle_card n).le
  unfold Hit at t
  rw [Nat.sub_add_cancel h] at t
  exact ⟨t.1,fun j U a b c => t.2 j U ⟨a,b,c⟩⟩

theorem L_zero (n k : ℕ) : L n k 0 = 2 := optimum_zero (idle_card n).le _

theorem L_one (n : ℕ) (h : 2 ≤ k) : L (n+1) k 1 = k+1 := by
  have t : Fintype.card (Idle (n+1)) = Fintype.card (Bit × Idle n) := by
    rw [Fintype.card_prod,idle_card,idle_card,show Fintype.card Bit = 2 from ZMod.card _,pow_succ']
  rw [L,optimum_congr (idle_card _).le t,optimum_one (idle_card _).le]
  omega

theorem L_clifford (n m : ℕ) : L n 2 m = m+2 := optimum_clifford (idle_card n).le _

theorem Realized.bound (h : Realized n k m j) (t : 2 ≤ k) : j ≤ L n k m := by
  obtain ⟨V,_,_,_,_,p,d,a,b,_,l,w,f⟩ := h
  have g : Fintype.card (Idle n) = Fintype.card V := (idle_card _).trans d.symm
  rw [L,optimum_congr (idle_card _).le g]
  apply w.trans
  apply (optimum_spec d.le).2 _ (reprMon (Mon.pure p))
  rw [Hit,Nat.sub_add_cancel t]
  exact ⟨a.1,b,f⟩

theorem L_unbounded (h : 3 ≤ k) (t : 2 ≤ m) (r : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, r ≤ L n k m := by
  obtain ⟨n₀,u⟩ := unbounded h t r
  exact ⟨n₀,fun n e => (u n e).bound (by omega)⟩

end
end PauliPeriod
