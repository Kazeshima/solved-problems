import PauliPeriod.ProjectiveRotor

/-! The maximum projective period on n qubits is of order n+k
uniformly for all n ≥ 1 and k ≥ 3. -/

namespace PauliPeriod

noncomputable section

def M (n k : ℕ) := optimumPeriod (Idle n) n (k-2)

variable {n k m : ℕ}

theorem M_spec (h : 2 ≤ k) :
    (∃ U : Unitary (Idle n), Level (Paulis _) k U ∧ ProjectivePeriod (M n k) U) ∧
      ∀ m (U : Unitary (Idle n)), Level (Paulis _) k U → ProjectivePeriod m U → m ≤ M n k := by
  have t := period_spec (k := k-2) (idle_card n).le
  rw [Nat.sub_add_cancel h] at t
  exact t

theorem M_upper (n : ℕ) (h : 2 ≤ k) : M n k ≤ n+k := by
  obtain ⟨U,u,p⟩ := (M_spec (n := n) h).1
  exact projective_upper (idle_card _).le h u p

theorem M_lower {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (h : 2 ≤ k) (t : Fintype.card V = 2^n) {U : Unitary V} (u : Level (Paulis _) k U)
    (p : ProjectivePeriod m U) : m ≤ M n k := by
  obtain ⟨e⟩ := coords (t.trans (idle_card n).symm)
  exact (M_spec h).2 m (relabel e U) ((level_relabel e).mpr u) ((relabel_period e).mpr p)

theorem M_phase (l : 1 ≤ n) (h : 2 ≤ k) : k-1 ≤ M n k := by
  obtain ⟨A,u,p⟩ := rotor_large (Idle (n-1)) (k-2)
  rw [Nat.sub_add_cancel h] at u
  have d : Fintype.card (Bit × Idle (n-1)) = 2^n := by
    rw [Fintype.card_prod,idle_card,show Fintype.card Bit = 2 from ZMod.card _,
      ← pow_succ',Nat.sub_add_cancel l]
  rw [show k-1 = k-2+1 by omega]
  exact M_lower h d u p

theorem M_counter (l : 14 ≤ n) (h : 3 ≤ k) :
    let a := (n-2)/6
    1+height a+a ≤ M n k := by
  have g := linear_all l
  exact M_lower (by omega) g.dimension (g.target.1.mono h) g.projective

theorem linear_estimate (l : 1 ≤ n) (h : 3 ≤ k) :
    n+k ≤ 8 * M n k ∧ M n k ≤ n+k := by
  refine ⟨?_,M_upper n (by omega)⟩
  have a := M_phase l (show 2 ≤ k by omega)
  by_cases e : 14 ≤ n
  · have t := M_counter e h
    dsimp only at t
    omega
  · omega

end
end PauliPeriod
