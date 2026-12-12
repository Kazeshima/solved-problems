import Fracton.PairRelation
import Fracton.Path

/-!
The kernel recursion for adding a pair. It is the elementary Jordan-block
identity for a Kronecker sum with a nilpotent 2×2 block.
-/

noncomputable section
namespace Fracton.Cube
open Module LinearMap Submodule Block

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem pair_power (R : Op V) (n : ℕ) (u : Quad V) :
    ((addPair R)^(n+1)) u = quad
      ((R^(n+1)) u.fst.fst + ((n+1:ℕ):ℂ) • (R^n) u.snd.snd)
      ((R^(n+1)) u.fst.snd) ((R^(n+1)) u.snd.fst) ((R^(n+1)) u.snd.snd) := by
  induction n with
  | zero => simp [addPair_apply]
  | succ n ih =>
    rw [pow_succ' _ (n+1),Module.End.mul_apply,ih,addPair_apply,pow_succ' R (n+1)]
    simp only [quad,pair_fst,pair_snd,Module.End.mul_apply,map_add,map_smul]
    have h : R ((R^n) u.snd.snd) = (R^(n+1)) u.snd.snd := by
      rw [pow_succ' R n,Module.End.mul_apply]
    rw [h]
    push_cast
    simp [add_smul,add_assoc]

def shear (R : Op V) (t : ℂ) : Quad V →ₗ[ℂ] PairSpace V where
  toFun := fun u => (u.fst.fst,u.fst.snd,u.snd.fst,R u.fst.fst + t • u.snd.snd)
  map_add' := by intro x y; simp [smul_add,add_comm,add_assoc,add_left_comm]
  map_smul' := by intro c x; simp [smul_add,smul_comm t c]

theorem shear_bijective (R : Op V) {t : ℂ} (ht : t ≠ 0) : Function.Bijective (shear R t) := by
  constructor
  · intro x y h
    obtain ⟨h₁,h₂,h₃,h₄⟩ : x.fst.fst = y.fst.fst ∧ x.fst.snd = y.fst.snd ∧
        x.snd.fst = y.snd.fst ∧ R x.fst.fst + t • x.snd.snd = R y.fst.fst + t • y.snd.snd := by
      simpa [shear] using h
    rw [h₁,add_right_inj] at h₄
    exact quad_ext h₁ h₂ h₃ (smul_right_injective _ ht h₄)
  · rintro ⟨x,y,z,w⟩
    exact ⟨quad x y z (t⁻¹ • (w-R x)),by simp [shear,quad,smul_inv_smul₀ ht]⟩

private theorem eqn (R : Op V) (n : ℕ) (u : Quad V) :
    u ∈ ker ((addPair R)^(n+1)) ↔
    shear R ((n+1:ℕ):ℂ) u ∈
      (ker (R^(n+2))).prod ((ker (R^(n+1))).prod ((ker (R^(n+1))).prod (ker (R^n)))) := by
  let t : ℂ := (n+1:ℕ)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast Nat.succ_ne_zero n
  let x := u.fst.fst
  let y := u.fst.snd
  let z := u.snd.fst
  let w := u.snd.snd
  let r := (R^(n+1)) x + t • (R^n) w
  have hr : (R^n) (R x + t • w) = r := by
    unfold r
    rw [map_add,map_smul,pow_succ,Module.End.mul_apply]
  have h (e : r = 0) : (R^(n+2)) x = 0 ↔ (R^(n+1)) w = 0 := by
    have hu := congrArg R e
    unfold r at hu
    rw [map_add,map_smul,map_zero] at hu
    have ex : R ((R^(n+1)) x) = (R^(n+2)) x := by rw [pow_succ' R (n+1),Module.End.mul_apply]
    have ew : R ((R^n) w) = (R^(n+1)) w := by rw [pow_succ' R n,Module.End.mul_apply]
    rw [← ex,← ew]
    constructor
    · intro h₁
      rw [h₁,zero_add] at hu
      exact (smul_eq_zero.mp hu).resolve_left ht
    · intro h₂
      rwa [h₂,smul_zero,add_zero] at hu
  rw [mem_ker,pair_power]
  change quad r ((R^(n+1)) y) ((R^(n+1)) z) ((R^(n+1)) w) = 0 ↔
    (R^(n+2)) x = 0 ∧ (R^(n+1)) y = 0 ∧ (R^(n+1)) z = 0 ∧ (R^n) (R x+t • w) = 0
  rw [hr]
  constructor
  · intro hu
    have e : r = 0 := congrArg (fun v : Quad V => v.fst.fst) hu
    exact ⟨(h e).mpr (congrArg (fun v : Quad V => v.snd.snd) hu),
      congrArg (fun v : Quad V => v.fst.snd) hu,
      congrArg (fun v : Quad V => v.snd.fst) hu,e⟩
  · rintro ⟨hx,hy,hz,e⟩
    exact quad_ext e hy hz ((h e).mp hx)

variable [FiniteDimensional ℂ V]

theorem nullity_step (R : Op V) (n : ℕ) :
    dim (ker ((addPair R)^(n+1))) =
      dim (ker (R^(n+2))) + (dim (ker (R^(n+1))) +
        (dim (ker (R^(n+1))) + dim (ker (R^n)))) := by
  let t : ℂ := (n+1:ℕ)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast Nat.succ_ne_zero n
  have hs := shear_bijective R ht
  have he : (ker ((addPair R)^(n+1))).map (shear R t) =
      (ker (R^(n+2))).prod ((ker (R^(n+1))).prod ((ker (R^(n+1))).prod (ker (R^n)))) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (eqn R n y).mp hy
    · intro hx
      obtain ⟨y,rfl⟩ := hs.2 x
      exact ⟨y,(eqn R n y).mpr hx,rfl⟩
  rw [← dim_map_inj _ _ hs.1,he,dim_prod,dim_prod,dim_prod]

end Fracton.Cube
