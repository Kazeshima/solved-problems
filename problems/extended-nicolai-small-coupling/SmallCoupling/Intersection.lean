import SmallCoupling.Singular

/-! Intersection of trial spaces gives the comparison of the two variational orders. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

variable [FiniteDimensional ℂ V] {k p : ℕ}

theorem high_le_low (a : Op V) (kp : finrank ℂ V < k+p)
    (kd : k ≤ finrank ℂ V) (pd : p ≤ finrank ℂ V) : high a p ≤ low a k := by
  apply csSup_le (expands_nonempty a pd)
  rintro t ⟨W,w,f⟩
  apply le_csInf (many_nonempty a kd)
  rintro r ⟨U,u,g⟩
  have b : 0 < finrank ℂ (W ⊓ U : Submodule ℂ V) := by
    have d := W.finrank_sup_add_finrank_inf_eq U
    have j := (W ⊔ U).finrank_le
    omega
  obtain ⟨v,hv,m⟩ := some_mem b
  exact le_of_mul_le_mul_right ((f v hv.1).trans (g v hv.2)) m

theorem variational_match (a : Op V) {r : ℝ} (kp : finrank ℂ V < k+p)
    (x : Many a r k) (y : Expands a r p) :
    low a k = r ∧ high a p = r := by
  have kd : k ≤ finrank ℂ V := by obtain ⟨W,rfl,_⟩ := x; exact W.finrank_le
  have pd : p ≤ finrank ℂ V := by obtain ⟨W,rfl,_⟩ := y; exact W.finrank_le
  have v := high_le_low a kp kd pd
  have b := x.bound (by omega)
  have c := y.bound (by omega)
  exact ⟨le_antisymm b (c.trans v),le_antisymm (v.trans b) c⟩

end SmallCoupling
