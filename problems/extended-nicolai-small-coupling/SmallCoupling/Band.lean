import SmallCoupling.Residue

/-! Variational counts for the small singular values of a linear map. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Module ContinuousLinearMap

omit [CompleteSpace V]

def SmallOn (a : Op V) (r : ℝ) (W : Submodule ℂ V) : Prop :=
  ∀ v ∈ W, ‖a v‖ ≤ r * ‖v‖

/-- At least k singular values at or below r, in variational form. -/
def Many (a : Op V) (r : ℝ) (k : ℕ) : Prop :=
  ∃ W : Submodule ℂ V, finrank ℂ W = k ∧ SmallOn a r W

/-- At most k singular values strictly below r, in variational form. -/
def Few (a : Op V) (r : ℝ) (k : ℕ) : Prop :=
  ∀ W : Submodule ℂ V, (∀ v ∈ W, v ≠ 0 → ‖a v‖ < r * ‖v‖) → finrank ℂ W ≤ k

variable [FiniteDimensional ℂ V]

theorem few_via {a p : Op V} {r : ℝ} {S : Submodule ℂ V}
    (j : ∀ x, p x ∈ S) (h : ∀ v, p v = 0 → r * ‖v‖ ≤ ‖a v‖) :
    Few a r (finrank ℂ S) := by
  intro W small
  let f := p.toLinearMap.comp W.subtype
  have t : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    by_cases z : x.val = 0
    · exact (Submodule.mem_bot ℂ).mpr (Subtype.ext z)
    exact (not_lt.mpr (h x (LinearMap.mem_ker.mp hx)) (small _ x.property z)).elim
  rw [← LinearMap.finrank_range_of_inj t]
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact j _

omit [FiniteDimensional ℂ V] in
theorem many_via {a p : Op V} {r : ℝ} {W : Submodule ℂ V}
    (j : Function.Injective p) (h : ∀ v ∈ W, ‖a (p v)‖ ≤ r * ‖p v‖) :
    Many a r (finrank ℂ W) := by
  let f := p.toLinearMap.comp W.subtype
  have inj : Function.Injective f := j.comp Subtype.val_injective
  refine ⟨LinearMap.range f,LinearMap.finrank_range_of_inj inj,?_⟩
  rintro _ ⟨x,rfl⟩
  exact h _ x.property

theorem gen_inv (a : Op V) :
    ∃ b : Op V, ∀ v ∈ LinearMap.range a.toLinearMap, a (b v) = v := by
  let f := a.toLinearMap
  obtain ⟨t,ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b,hb⟩ := t.exists_extend
  refine ⟨LinearMap.toContinuousLinearMap b,?_⟩
  intro v hv
  let x : LinearMap.range f := ⟨v,hv⟩
  have u : b v = t x := DFunLike.congr_fun hb x
  change a (b v) = v
  rw [u]
  exact congrArg Subtype.val (DFunLike.congr_fun ht x)

end SmallCoupling
