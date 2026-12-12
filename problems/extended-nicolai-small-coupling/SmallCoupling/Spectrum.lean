import SmallCoupling.VariationalOrder
import SmallCoupling.AllLevels
import Mathlib.Data.Fin.Tuple.Sort

/-! The ordered levels, repeated according to multiplicity, diagonalize the physical Hamiltonian. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module ContinuousLinearMap

variable [FiniteDimensional ℂ V]

theorem ordered_basis {a : Op V} (ha : star a = a) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (f : Fin (finrank ℂ V) → ℝ),
      Ordered a b f := by
  have t : a.toLinearMap.IsSymmetric := by
    intro x y
    change inner (𝕜 := ℂ) (a x) y = inner (𝕜 := ℂ) x (a y)
    rw [← adjoint_inner_right a,← star_eq_adjoint,ha]
  let e := t.eigenvalues rfl
  let j := Tuple.sort (fun i => |e i|)
  let b := t.eigenvectorBasis rfl
  refine ⟨b.reindex j.symm,e ∘ j,?_,?_,Tuple.monotone_sort (fun i => |e i|)⟩
  · intro i
    rw [b.reindex_apply]
    exact t.apply_eigenvectorBasis rfl (j i)
  · intro x i
    rw [b.repr_reindex,b.repr_reindex]
    exact t.eigenvectorBasis_apply_self_apply rfl x (j i)

namespace Chain
variable {n : ℕ} [NeZero n] (L : Chain n V)

theorem level_basis (g : ℝ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V,
      Monotone (fun i : Fin (finrank ℂ V) => L.level g (i.val+1)) ∧
      ∀ i, H (L.Q g) (b i) = (L.level g (i.val+1):ℂ) • b i := by
  obtain ⟨b,e,h⟩ := ordered_basis (dirac_self (L.Q g))
  refine ⟨b,?_,?_⟩
  · intro i j ij
    simp only [level,(h.identify _).1]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.order ij) _
  · intro i
    rw [← dirac_sq (L.Q_nil g),mul_apply,h.act,map_smul,h.act,smul_smul,
      level,(h.identify i).1,sq_abs,pow_two,Complex.ofReal_mul]

theorem physical_basis (g : ℝ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V,
      Monotone (fun i : Fin (finrank ℂ V) => L.holes.level g (i.val+1)) ∧
      ∀ i, H (L.physical g) (b i) = (L.holes.level g (i.val+1):ℂ) • b i := by
  rw [L.physical_eq]
  exact L.holes.level_basis g

end Chain
end SmallCoupling
