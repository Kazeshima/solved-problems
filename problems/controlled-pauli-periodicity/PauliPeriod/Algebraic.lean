import PauliPeriod.Cutoff

/-! For algebraic entries it suffices to bound the degree of each entry
separately. No common number field has to be constructed. -/

namespace PauliPeriod

noncomputable section

open Polynomial Function

def DegreeAtMost (D : ℕ) (z : ℂ) :=
  ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ D ∧ aeval z q = 0

theorem DegreeAtMost.returns {z : ℂ} {p : ℕ} (h : DegreeAtMost (2^p) z)
    (σ : RingAut ℂ) : ∃ a : ℕ, Odd a ∧ IsPeriodicPt σ (2^p*a) z := by
  classical
  obtain ⟨q,hq,d,e⟩ := h
  have B : (q.aroots ℂ).toFinset.card < (Finset.range (2^p+1)).card := by
    rw [Finset.card_range]
    refine Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans ?_)
    rw [aroots]
    exact (card_roots' _).trans ((natDegree_map _).trans_le d)
  let f : ℂ →ₐ[ℚ] ℂ := { σ.toRingHom with commutes' := fun a => by simp }
  have y (i : ℕ) : σ^[i] z ∈ (q.aroots ℂ).toFinset := by
    rw [Multiset.mem_toFinset,mem_aroots]
    refine ⟨hq,?_⟩
    induction i with
    | zero => exact e
    | succ i ih =>
      rw [iterate_succ_apply']
      change aeval (f _) q = 0
      rw [aeval_algHom_apply,ih,map_zero]
  obtain ⟨i,hi,j,hj,diff,t⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    B (f := fun i => σ^[i] z) (fun i _ => y i)
  simp only [Finset.mem_range] at hi hj
  wlog w : i < j generalizing i j
  · apply this j i <;> first | exact t.symm | omega
  have v : IsPeriodicPt σ (j-i) z := by
    apply σ.injective.iterate i
    change σ^[i] (σ^[j-i] z) = _
    rw [← iterate_add_apply,Nat.add_sub_of_le w.le]
    exact t.symm
  obtain ⟨a,u,g⟩ := odd_expand (n := p) (t := j-i) (by omega) (by omega)
  exact ⟨a,u,v.trans_dvd g⟩

variable {V : Type} [Fintype V] [DecidableEq V] {U : Unitary V} {n p : ℕ}

theorem regular_entries (h : ∀ i j, DegreeAtMost (2^p) (U.val i j)) : Regular p U := by
  intro _ _ σ _ _
  have g (a : V × V) := (h a.1 a.2).returns σ
  let f (a : V × V) := Classical.choose (g a)
  have e (a : V × V) : Odd (f a) ∧ IsPeriodicPt σ (2^p*f a) (U.val a.1 a.2) :=
    Classical.choose_spec (g a)
  refine ⟨∏ a, f a,?_,?_⟩
  · exact Finset.prod_induction f Odd (fun _ _ => Odd.mul) odd_one (fun a _ => (e a).1)
  ext i j : 1
  rw [act_entry,aut_iter]
  exact (e (i,j)).2.trans_dvd (mul_dvd_mul (dvd_refl _)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))

variable [AddCommGroup V] [Module Bit V]

theorem algebraic_test (d : Fintype.card V ≤ 2^n)
    (h : ∀ i j, DegreeAtMost (2^p) (U.val i j)) :
    (∃ k, Level (Paulis _) k U) ↔ Level (Paulis _) (cutoff (Fintype.card V) n p + 1) U :=
  finite_test (regular_entries h) d

theorem algebraic_cutoff (d : Fintype.card V ≤ 2^n)
    (h : ∀ i j, IsAlgebraic ℚ (U.val i j)) :
    ∃ p : ℕ, (∀ i j, DegreeAtMost (2^p) (U.val i j)) ∧
      ((∃ k, Level (Paulis _) k U) ↔
        Level (Paulis _) (cutoff (Fintype.card V) n p + 1) U) := by
  let f (a : V × V) := (minpoly ℚ (U.val a.1 a.2)).natDegree
  let m := Finset.univ.sup f
  have e (i j : V) : DegreeAtMost (2^m) (U.val i j) := by
    refine ⟨_,minpoly.ne_zero (h i j).isIntegral,?_,minpoly.aeval _ _⟩
    exact (Finset.le_sup (f := f) (Finset.mem_univ (i,j))).trans
      (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact ⟨m,e,algebraic_test d e⟩

end
end PauliPeriod
