import SmallCoupling.Singular

/-! Variational positivity for the indices before the rank cutoff. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem map_dim {W : Submodule ℂ V} (f : V →ₗ[ℂ] U)
    (h : ∀ x ∈ W, f x = 0 → x = 0) : finrank ℂ (W.map f) = finrank ℂ W := by
  let g := f.comp W.subtype
  have t : Function.Injective g := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun x hx => Subtype.ext (h x x.property hx)))
  have b := LinearMap.finrank_range_of_inj t
  rwa [show g = f.comp W.subtype from rfl,LinearMap.range_comp,range_subtype] at b

variable [FiniteDimensional ℂ V] {k : ℕ}

theorem high_pos (a : Op V) (p : 0 < k)
    (d : k ≤ finrank ℂ (LinearMap.range a.toLinearMap)) : 0 < high a k := by
  obtain ⟨J,hJ⟩ := gen_inv a
  obtain ⟨W,t⟩ := subspace_size d
  let g := J.toLinearMap.comp (LinearMap.range a.toLinearMap).subtype
  have h (x : LinearMap.range a.toLinearMap) : a (g x) = x := hJ _ x.property
  have e : finrank ℂ (W.map g) = k := by
    refine (map_dim g ?_).trans t
    intro x _ hx
    apply Subtype.ext
    rw [← h x,hx,map_zero]
    rfl
  have c : 0 < 1 + ‖J‖ := by positivity
  apply lt_of_lt_of_le (inv_pos.mpr c)
  apply Expands.bound _ p
  refine ⟨W.map g,e,?_⟩
  rintro _ ⟨x,_,rfl⟩
  rw [h,inv_mul_le_iff₀ c]
  exact (J.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem low_pos (a : Op V) (p : finrank ℂ (LinearMap.ker a.toLinearMap) < k)
    (d : k ≤ finrank ℂ V) : 0 < low a k := by
  obtain ⟨J,hJ⟩ := gen_inv a
  have c : 0 < 1 + ‖J‖ := by positivity
  have h : ∀ x, (1 - J*a) x ∈ LinearMap.ker a.toLinearMap := by
    intro x
    change a ((1 - J*a) x) = 0
    rw [sub_apply,one_apply,mul_apply,map_sub,hJ (a x) ⟨x,rfl⟩,sub_self]
  have z : Few a (1 + ‖J‖)⁻¹ (finrank ℂ (LinearMap.ker a.toLinearMap)) := by
    apply few_via h
    intro v hv
    rw [sub_apply,one_apply,mul_apply] at hv
    rw [inv_mul_le_iff₀ c]
    exact (le_of_eq (congrArg norm (sub_eq_zero.mp hv))).trans
      ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _)))
  apply lt_of_lt_of_le (inv_pos.mpr c)
  apply le_csInf (many_nonempty a d)
  rintro t ⟨W,w,b⟩
  by_contra! e
  have f := z W (fun v hv h0 => (b v hv).trans_lt
    (mul_lt_mul_of_pos_right e (norm_pos_iff.mpr h0)))
  omega

end SmallCoupling
