import SmallCoupling.Ladder

/-! The charge-reversing involution pairs the bottoms at charges k and m-1-k. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

structure Conjugated (q N C : Op V) (m : ℕ) : Prop extends Ladder q N m where
  flip : N*C = (m:ℂ) • C - C*N
  commute : C*H q = H q*C
  square : q*C*(q*C) = q*star q

namespace Conjugated

variable {q N C : Op V} {m : ℕ} (a : Conjugated q N C m) {E : ℝ}
include a

theorem maps {x : V} {k : ℤ} (h : x ∈ ofCharge N (bottom q E) k) :
    (q*C) x ∈ ofCharge N (bottom q E) ((m:ℤ)-1-k) := by
  obtain ⟨b,w⟩ := mem_charge.mp h
  apply mem_charge.mpr
  refine ⟨ParticleHole.maps_bottom a.nil a.commute x b,?_⟩
  have t := DFunLike.congr_fun a.flip x
  rw [mul_apply,sub_apply,smul_apply,mul_apply,w,map_smul] at t
  have z : N (C x) = (((m:ℤ)-k:ℤ):ℂ) • C x := by
    rw [Int.cast_sub,Int.cast_natCast,sub_smul,t]
  rw [mul_apply,show (m:ℤ)-1-k = (m:ℤ)-k-1 by omega]
  exact a.down z

theorem invert {x : V} {k : ℤ} (h : x ∈ ofCharge N (bottom q E) k) :
    (q*C) ((q*C) x) = (E:ℂ) • x := by
  rw [← mul_apply,a.square,mul_apply]
  exact on_bottom (mem_charge.mp h).1

theorem bottom_le [FiniteDimensional ℂ V] (e : E ≠ 0) (k : ℤ) :
    bottomDim q N E k ≤ bottomDim q N E ((m:ℤ)-1-k) := by
  let S := ofCharge N (bottom q E)
  let f : S k →ₗ[ℂ] S ((m:ℤ)-1-k) :=
    (q*C).toLinearMap.restrict fun _ h => a.maps h
  have h : Function.Injective f := by
    intro x y he
    have d : (q*C) x = (q*C) y := congrArg Subtype.val he
    have t := congrArg (q*C) d
    rw [a.invert x.property,a.invert y.property] at t
    have b : (E:ℂ) ≠ 0 := by exact_mod_cast e
    have g := congrArg (fun v : V => (E:ℂ)⁻¹ • v) t
    exact Subtype.ext (by simpa only [inv_smul_smul₀ b] using g)
  exact LinearMap.finrank_le_finrank_of_injective h

theorem mirror [FiniteDimensional ℂ V] (e : E ≠ 0) (k : ℤ) :
    bottomDim q N E k = bottomDim q N E ((m:ℤ)-1-k) := by
  apply le_antisymm (a.bottom_le e k)
  simpa only [sub_sub_cancel] using a.bottom_le e ((m:ℤ)-1-k)

end Conjugated
end SmallCoupling
