import SmallCoupling.Dirac
import Fracton.Cone
import Mathlib.LinearAlgebra.Determinant

/-! Positive-energy supersymmetry doublets. A determinant test for even dimension. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

def space (q : Op V) (E : ℝ) := End.eigenspace (H q).toLinearMap (E:ℂ)

def bottom (q : Op V) (E : ℝ) := space q E ⊓ LinearMap.ker q.toLinearMap

variable {q : Op V} {E : ℝ}

theorem mem_space {x : V} : x ∈ space q E ↔ H q x = (E:ℂ) • x :=
  End.mem_eigenspace_iff

theorem preserve (h : ac q q = 0) {x : V} (hx : x ∈ space q E) :
    q x ∈ space q E ∧ star q x ∈ space q E := by
  constructor
  · rw [mem_space,← map_smul,← mem_space.mp hx]
    simp [H,ac,nil_apply h]
  · rw [mem_space,← map_smul,← mem_space.mp hx]
    simp [H,ac,nil_apply (ac_star_zero h)]

theorem on_bottom {x : V} (hx : x ∈ bottom q E) : q (star q x) = (E:ℂ) • x := by
  have t := mem_space.mp hx.1
  have e : q x = 0 := hx.2
  rwa [H,ac,add_apply,mul_apply,mul_apply,e,map_zero,add_zero] at t

theorem doublets [FiniteDimensional ℂ V] (h : ac q q = 0) (e : E ≠ 0) :
    finrank ℂ (space q E) = 2 * finrank ℂ (bottom q E) := by
  have t : (space q E).map q.toLinearMap = bottom q E := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(preserve h hv).1,nil_apply h v⟩
    · intro hx
      refine ⟨(E:ℂ)⁻¹ • star q x,(space q E).smul_mem _ (preserve h hx.1).2,?_⟩
      change q _ = _
      rw [map_smul,on_bottom hx,inv_smul_smul₀ (by exact_mod_cast e)]
  have d := Fracton.dim_map (space q E) q.toLinearMap
  rw [t] at d
  unfold Fracton.dim Fracton.size bottom at *
  omega

omit [CompleteSpace V] in
theorem even_via_det {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (j k : End ℂ W) {z : ℂ} (hz : z ≠ 0)
    (jj : j.comp j = z • LinearMap.id)
    (kk : k.comp k = (-z) • LinearMap.id) (jk : j.comp k = -(k.comp j)) :
    Even (finrank ℂ W) := by
  have f {a : End ℂ W} {r : ℂ} (h : r ≠ 0) (t : a.comp a = r • LinearMap.id) :
      a.det ≠ 0 := by
    have d := congrArg LinearMap.det t
    rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one] at d
    intro e
    rw [e,zero_mul] at d
    exact (pow_ne_zero _ h) d.symm
  have d := congrArg LinearMap.det jk
  rw [← neg_one_smul ℂ (k.comp j),LinearMap.det_smul,LinearMap.det_comp,
    LinearMap.det_comp,mul_comm (k.det)] at d
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
  apply mul_right_cancel₀ (mul_ne_zero (f hz jj) (f (neg_ne_zero.mpr hz) kk))
  rw [one_mul,← d]

end SmallCoupling
