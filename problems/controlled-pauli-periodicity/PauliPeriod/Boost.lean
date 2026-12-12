import PauliPeriod.Seed

/-! Padding a certified family by an exact higher-level involution. -/

namespace PauliPeriod

noncomputable section

def Realized (n k m r : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : AddCommGroup V)
    (_ : Module Bit V) (p : Equiv.Perm V),
    let U := reprMon (Mon.pure p)
    Fintype.card V = 2^n ∧ ExactLevel (Paulis _) k U ∧
      Period (Paulis _) m U ∧ ProjectivePeriod m U ∧
      ∃ l, r ≤ l ∧ ExactLevel (Paulis _) l (ctrl U)

variable {V W ι κ : Type} [AddCommGroup V] [AddCommGroup W]
variable {p : Equiv.Perm V} {q : Equiv.Perm W} {D : Flag V ι}

theorem Stage.pull_right {k : ℕ} {a : Mon V} {b : Mon W}
    (h : Stage (pauli _) k (PauliPeriod.fuse a b)) : Stage (pauli _) k b := by
  induction k generalizing a b with
  | zero =>
    refine ⟨(translate_iff.mp h.1).2,?_⟩
    intro v x y
    simpa [PauliPeriod.fuse,inc] using h.2 (0,v) (0,x) (0,y)
  | succ k ih =>
    rw [stage_succ] at h ⊢
    intro z hz
    have e := h _ (fuse_mem ((pauli V).one_mem) hz)
    rw [fuse_mul,fuse_inv,fuse_mul] at e
    exact ih e

theorem period_extend {m : ℕ} (a : Period (pauli _) m (Mon.pure p))
    (e : q^2 = 1) (l : 0 < m) : Period (pauli _) m (Mon.pure (joinPerm p q)) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [period_succ,← map_pow,← map_pow,pure_pauli,pure_pauli] at a
    refine period_join a.1 ?_ (fun h => a.2 h.1)
    rw [pow_succ',pow_mul,e,one_pow]
    exact translation_one _

variable [Fintype V] [DecidableEq V] [Module Bit V]

theorem boost {n k m r : ℕ}
    (a : ExactLevel (pauli _) 3 (Mon.pure p)) (t : D.Tri p)
    (b : Period (pauli _) m (Mon.pure p)) (l : 0 < m)
    (h : Fintype.card V = 2^n)
    (d : V) (w : ¬ Translation ((p * translate d)^(2^r))) :
    Realized (n+(k+3)) (k+3) m (r+3) := by
  obtain ⟨W,κ,_,_,_,_,E,q,g,u,e,v⟩ := higher_seed (k+1)
  have f := period_extend b e l
  refine ⟨V × W,inferInstance,inferInstance,inferInstance,inferInstance,joinPerm p q,?_,?_,
    period_unitary.mpr f,pure_projective_period f,?_⟩
  · rw [Fintype.card_prod,h,g,← pow_add]
  · rw [exact_unitary,← fuse_pure]
    simp only [ExactLevel,level_succ] at a v ⊢
    exact ⟨(a.1.mono (by omega)).fuse v.1,fun e => v.2 ⟨e.1,Stage.pull_right e.2⟩⟩
  · rw [ctrl_pure]
    obtain ⟨j,l',z⟩ := exact_at_least (r := r+2) (t.join u).controlled.member (by
      rw [level_succ]
      intro h'
      have c := control_lower_translate h' (d,0)
      rw [show translate (d,(0 : W)) = joinPerm (translate d) (translate 0) from rfl,
        join_mul,join_pow,translate_iff] at c
      exact w c.1)
    exact ⟨j,l',exact_unitary.mpr z⟩

end
end PauliPeriod
