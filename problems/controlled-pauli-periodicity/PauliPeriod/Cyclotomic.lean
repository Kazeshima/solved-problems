import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Cyclotomic.Rat
import Mathlib.Tactic.Positivity

/-! A complex field automorphism acting by fifth powers on a prescribed
finite group of dyadic roots. No algebraicity of gate entries is required. -/

namespace PauliPeriod

noncomputable section

open IntermediateField

theorem extend_complex (K : Type) [Field K] [Algebra K ℂ] (e : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (e a) := by
  obtain ⟨ι,v,h⟩ := exists_isTranscendenceBasis' K ℂ
  let S := Algebra.adjoin K (Set.range v)
  letI : IsAlgClosure S ℂ := ⟨inferInstance,h.isAlgebraic⟩
  let θ := h.1.aevalEquiv
  let φ : S ≃+* S :=
    θ.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι e).trans θ.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply K S ℂ, IsAlgClosure.equivOfEquiv_algebraMap,
    IsScalarTower.algebraMap_apply K S ℂ (e a)]
  congr 1
  change θ (MvPolynomial.mapEquiv ι e (θ.symm (algebraMap K S a))) = _
  rw [θ.symm.commutes]
  change θ (MvPolynomial.mapEquiv ι e (MvPolynomial.C a)) = _
  rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
  exact θ.commutes _

theorem primitive_action {d : ℕ} [NeZero d] {u v : ℂ}
    (hu : IsPrimitiveRoot u d) (hv : IsPrimitiveRoot v d) :
    ∃ σ : ℂ ≃+* ℂ, σ u = v := by
  have ir := Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)
  have he : minpoly ℚ u = minpoly ℚ v :=
    (hu.minpoly_eq_cyclotomic_of_irreducible ir).symm.trans
      (hv.minpoly_eq_cyclotomic_of_irreducible ir)
  have alg : IsAlgebraic ℚ u :=
    ⟨_,ir.ne_zero,by rw [hu.minpoly_eq_cyclotomic_of_irreducible ir,minpoly.aeval]⟩
  have eqF : ℚ⟮v⟯ = ℚ⟮u⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · obtain ⟨i,_,e⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
      rw [← e]
      exact pow_mem (mem_adjoin_simple_self _ _) _
    · obtain ⟨i,_,e⟩ := hv.eq_pow_of_pow_eq_one hu.pow_eq_one
      rw [← e]
      exact pow_mem (mem_adjoin_simple_self _ _) _
  let f := (minpoly.algEquiv alg he).trans (equivOfEq eqF)
  obtain ⟨σ,hσ⟩ := extend_complex _ f.toRingEquiv
  refine ⟨σ,?_⟩
  have t := hσ (AdjoinSimple.gen ℚ u)
  change σ u = ((equivOfEq eqF (minpoly.algEquiv alg he (AdjoinSimple.gen ℚ u))) : ℂ) at t
  rw [minpoly.algEquiv_apply] at t
  exact t

theorem fifth_action (r : ℕ) :
    ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧
      ∀ z : ℂ, z^(2^r) = 1 → σ z = z^5 := by
  have h := Complex.isPrimitiveRoot_exp (2^(r+2)) (by positivity)
  have hp := h.pow_of_coprime 5 (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 5 2))
  obtain ⟨σ,e⟩ := primitive_action h hp
  have u (z : ℂ) (t : z^(2^(r+2)) = 1) : σ z = z^5 := by
    obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one t
    rw [map_pow,e,pow_right_comm]
  refine ⟨σ,?_,fun z hz => u z ?_⟩
  · rw [u Complex.I, show 5 = 4+1 by decide, pow_succ,Complex.I_pow_four,one_mul]
    rw [Nat.add_comm r, pow_add, pow_mul, show 2^2 = 4 by decide,
      Complex.I_pow_four,one_pow]
  · rw [pow_add,pow_mul,hz,one_pow]

end
end PauliPeriod
