import PauliPeriod.Search

/-! The exact finite maximum, including its values in the bounded regimes. -/

namespace PauliPeriod

noncomputable section

def optimum (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (n k m : ℕ) :=
  if h : (answers V n k m).Nonempty then (answers V n k m).max' h else 0

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {n k m j : ℕ} {U : Unitary V}

theorem answers_nonempty (d : Fintype.card V ≤ 2^n) : (answers V n k m).Nonempty :=
  ⟨m+2,(mem_answers d).mpr (period_examples V k m)⟩

theorem optimum_spec (d : Fintype.card V ≤ 2^n) :
    (∃ U : Unitary V, Hit k m (optimum V n k m) U) ∧
      ∀ j (U : Unitary V), Hit k m j U → j ≤ optimum V n k m := by
  rw [optimum,dif_pos (answers_nonempty d)]
  exact ⟨(mem_answers d).mp (Finset.max'_mem _ _),
    fun j U h => Finset.le_max' _ j ((mem_answers d).mpr ⟨U,h⟩)⟩

theorem lower_clifford (d : Fintype.card V ≤ 2^n) (k m : ℕ) : m+2 ≤ optimum V n k m := by
  obtain ⟨U,t⟩ := period_examples V k m
  exact (optimum_spec d).2 _ _ t

theorem ExactLevel.le {G : Type} [Group G] {P : Subgroup G} {U : G} {a b : ℕ}
    (h : ExactLevel P a U) (t : Level P b U) : a ≤ b := by
  apply Nat.le_of_not_gt
  exact fun e => h.2 (t.mono (Nat.le_sub_one_of_lt e))

theorem optimum_clifford (d : Fintype.card V ≤ 2^n) (m : ℕ) : optimum V n 0 m = m+2 := by
  refine Nat.le_antisymm ?_ (lower_clifford d 0 m)
  obtain ⟨U,h,t,e⟩ := (optimum_spec (k := 0) (m := m) d).1
  exact e.le (level_succ.mpr (clifford_control h.2 t.1))

theorem optimum_zero (d : Fintype.card V ≤ 2^n) (k : ℕ) : optimum V n k 0 = 2 := by
  refine Nat.le_antisymm ?_ (lower_clifford d k 0)
  obtain ⟨U,_,t,e⟩ := (optimum_spec (k := k) (m := 0) d).1
  have p := t.1
  rw [pow_zero,pow_one] at p
  exact e.le (level_succ.mpr (controlled_pauli p))

theorem optimum_one (d : Fintype.card V ≤ 2^n) (k : ℕ) :
    optimum (Bit × V) (n+1) k 1 = k+3 := by
  have h : Fintype.card (Bit × V) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card _,pow_succ']
    exact Nat.mul_le_mul_left _ d
  obtain ⟨⟨U,e,t,g⟩,w⟩ := optimum_spec (k := k) (m := 1) h
  obtain ⟨A,u,v,y⟩ := sharp_one V k
  exact Nat.le_antisymm (g.le (level_succ.mpr (controlled_square e.2 t.1)))
    (w _ A ⟨u.1,v,y⟩)

end
end PauliPeriod
