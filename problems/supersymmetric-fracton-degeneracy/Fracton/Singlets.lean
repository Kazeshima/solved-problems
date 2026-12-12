import Fracton.Transfer
import Fracton.PairRelation

/-! Characterize the minimizing vectors through the common nullspace of R and R†. -/

noncomputable section
namespace Fracton.Cube
open Module LinearMap Submodule Block

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {g r : ℝ}

def spine (g r : ℝ) : V →ₗ[ℂ] Quad V where
  toFun := fun x => quad ((r:ℂ) • x) 0 0 ((g:ℂ) • x)
  map_add' := by intro x y; apply quad_ext <;> simp [quad,smul_add]
  map_smul' := by intro c x; apply quad_ext <;> simp [quad,smul_comm (g:ℂ) c,smul_comm (r:ℂ) c]

omit [FiniteDimensional ℂ V] in
theorem spine_apply (x : V) :
    spine g r x = quad ((r:ℂ) • x) 0 0 ((g:ℂ) • x) := rfl

omit [FiniteDimensional ℂ V] in
theorem spine_injective (g : ℝ) (hr : 0 < r) :
    Function.Injective (spine g r : V →ₗ[ℂ] Quad V) := by
  intro x y h
  have he : (r:ℂ) • x = (r:ℂ) • y := congrArg (fun z : Quad V => z.fst.fst) h
  exact smul_right_injective _ (by exact_mod_cast hr.ne') he

private theorem tt (g : ℝ) (x : Quad V) :
    transfer g (adjoint (transfer g) x) =
      quad (((g:ℂ)^2+1) • x.fst.fst - (g:ℂ) • x.snd.snd)
        ((g:ℂ)^2 • x.fst.snd) ((g:ℂ)^2 • x.snd.fst)
        ((g:ℂ)^2 • x.snd.snd - (g:ℂ) • x.fst.fst) := by
  rw [transfer_adj]
  apply quad_ext <;> simp only [transfer,LinearMap.coe_mk,AddHom.coe_mk,quad,pair_fst,pair_snd] <;> module

private theorem tt_spine (hg : g^2 = r^2+r) (x : V) :
    transfer g (adjoint (transfer g) (spine g r x)) = ((r^2:ℝ):ℂ) • spine g r x := by
  have hc : (g:ℂ)^2 = (r:ℂ)^2+r := by exact_mod_cast hg
  rw [tt,spine_apply]
  apply quad_ext <;> simp only [quad,pair_fst,pair_snd,WithLp.smul_fst,WithLp.smul_snd,
    Complex.ofReal_pow,smul_smul,smul_zero,← pow_two,hc] <;> module

private theorem tt_components (hg : g^2 = r^2+r) (hr : 0 < r) {x : Quad V}
    (h : transfer g (adjoint (transfer g) x) = ((r^2:ℝ):ℂ) • x) :
    x.fst.snd = 0 ∧ x.snd.fst = 0 ∧ (r:ℂ) • x.snd.snd = (g:ℂ) • x.fst.fst := by
  have hc : (g:ℂ)^2 = (r:ℂ)^2+r := by exact_mod_cast hg
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [tt,hc,Complex.ofReal_pow] at h
  have hy : ((r:ℂ)^2+r) • x.fst.snd = (r:ℂ)^2 • x.fst.snd :=
    congrArg (fun z : Quad V => z.fst.snd) h
  have hz : ((r:ℂ)^2+r) • x.snd.fst = (r:ℂ)^2 • x.snd.fst :=
    congrArg (fun z : Quad V => z.snd.fst) h
  have hw : ((r:ℂ)^2+r) • x.snd.snd - (g:ℂ) • x.fst.fst = (r:ℂ)^2 • x.snd.snd :=
    congrArg (fun z : Quad V => z.snd.snd) h
  rw [add_smul,add_eq_left] at hy hz
  rw [add_smul,add_sub_assoc,add_eq_left,sub_eq_zero] at hw
  exact ⟨(smul_eq_zero.mp hy).resolve_left hn,(smul_eq_zero.mp hz).resolve_left hn,hw⟩

theorem core_eq (hg : g^2 = r^2+r) (hr : 0 < r) (R : Op V) :
    core (transfer g) (residual R) (r^2) = (singlets R).map (spine g r) := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hg' : g ≠ 0 := by intro h; rw [h] at hg; nlinarith
  ext x
  rw [mem_core]
  constructor
  · rintro ⟨⟨h,h'⟩,ht⟩
    obtain ⟨hy,hz,hw⟩ := tt_components hg hr ht
    let u := (r:ℂ)⁻¹ • x.fst.fst
    have e₁ : (r:ℂ) • u = x.fst.fst := smul_inv_smul₀ hr' _
    have e₂ : (g:ℂ) • u = x.snd.snd := by
      apply smul_right_injective _ hr'
      change (r:ℂ) • ((g:ℂ) • u) = (r:ℂ) • x.snd.snd
      rw [smul_comm (r:ℂ) (g:ℂ),e₁,hw]
    have e : spine g r u = x := quad_ext e₁ hy.symm hz.symm e₂
    rw [← e,spine_apply] at h h'
    have h₁ := congrArg (fun z : Quad V => z.snd.fst) h
    rw [residual_adj] at h'
    have h₂ := congrArg (fun z : Quad V => z.fst.snd) h'
    simp [residual,quad,hg'] at h₁
    simp [quad,hr.ne'] at h₂
    exact ⟨u,⟨h₁,h₂⟩,e⟩
  · rintro ⟨u,hu,rfl⟩
    have h₁ : R u = 0 := hu.1
    have h₂ : adjoint R u = 0 := hu.2
    refine ⟨⟨?_,?_⟩,tt_spine hg u⟩
    · apply quad_ext <;> simp [residual,spine_apply,quad,h₁]
    · rw [residual_adj]
      apply quad_ext <;> simp [spine_apply,quad,h₂]

theorem active_count (hg : g^2 = r^2+r) (hr : 0 < r) (R : Op V) :
    dim (level (active g R) (r^2)) = 2 * dim (singlets R) := by
  unfold active
  rw [(data hg hr R).multiplicity,core_eq hg hr,dim_map_inj _ _ (spine_injective _ hr)]

end Fracton.Cube
