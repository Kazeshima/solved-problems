import SmallCoupling.Distortion

/-! From a small-singular-value subspace of the compression to the full Dirac pencil. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] {k : ℕ} {r g : ℝ} {C : Op V}

theorem corrector_pencil (hc : ∀ v : L.K₀, L.D (C v) = L.X v - (L.effective v:V))
    (v : L.K₀) (g : ℝ) :
    dirac (L.Q g) ((1-g • C) v) = g • ((L.effective v:V) - g • (L.X*C) v) := by
  rw [L.pencil,add_apply,smul_apply,sub_apply,one_apply,smul_apply,map_sub,L.D_zero,
    L.D.map_smul_of_tower,hc,map_sub,L.X.map_smul_of_tower,mul_apply,smul_sub,
    smul_sub,smul_sub]
  abel

theorem to_full (hr : 0 ≤ r) (h : Many L.effective r k)
    (hc : ∀ v : L.K₀, L.D (C v) = L.X v - (L.effective v:V))
    (hg : |g| * ‖C‖ ≤ 1/2) :
    Many (dirac (L.Q g)) (|g| * distorted r ‖L.X*C‖ ‖C‖ g) k := by
  obtain ⟨W,t,f⟩ := h
  let a := (1-g • C : Op V).toLinearMap.comp L.K₀.subtype
  have e : finrank ℂ (W.map a) = k := by
    refine (map_dim _ ?_).trans t
    intro x _ hx
    apply Subtype.ext
    apply near_inj hg
    rw [Submodule.coe_zero,map_zero]
    exact hx
  refine ⟨W.map a,e,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  change ‖dirac (L.Q g) ((1-g • C) v)‖ ≤ _ * ‖(1-g • C) v‖
  rw [L.corrector_pencil hc,norm_smul g,Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply distort (x := ‖(v:V)‖) hr (norm_nonneg _) hg
  · apply loss
    rw [sub_apply,one_apply,smul_apply,sub_sub_cancel,norm_smul g,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.le_opNorm _) (abs_nonneg _)
  · apply (norm_sub_le _ _).trans
    rw [norm_smul g,Real.norm_eq_abs,add_mul,mul_assoc]
    exact add_le_add (f v hv) (mul_le_mul_of_nonneg_left ((L.X*C).le_opNorm _) (abs_nonneg _))

end Chain
end SmallCoupling
