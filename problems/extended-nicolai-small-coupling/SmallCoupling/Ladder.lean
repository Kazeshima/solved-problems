import SmallCoupling.ChargeSum
import SmallCoupling.Fourfold

/-! Positive-energy supersymmetry doublets resolved by physical particle number. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

structure Ladder (q N : Op V) (m : ℕ) : Prop extends Counted N m where
  nil : ac q q = 0
  lower : comm N q = -q

def sectorDim (q N : Op V) (E : ℝ) (k : ℤ) := finrank ℂ (ofCharge N (space q E) k)

def bottomDim (q N : Op V) (E : ℝ) (k : ℤ) := finrank ℂ (ofCharge N (bottom q E) k)

namespace Ladder
variable {q N : Op V} {m : ℕ} (a : Ladder q N m) {E : ℝ}
include a

theorem upper : comm N (star q) = star q := by
  have t := congrArg star a.lower
  rw [comm,star_sub,star_mul,star_mul,a.self,star_neg,← neg_sub,neg_inj] at t
  exact t

theorem number_H : N*H q = H q*N := by
  have t : comm N (H q) = comm N (q*star q) + comm N (star q*q) := by
    unfold comm H ac
    noncomm_ring
  rw [comm_mul,comm_mul N (star q),a.lower,a.upper] at t
  apply sub_eq_zero.mp
  change comm N (H q) = 0
  rw [t]
  noncomm_ring

theorem stable {x : V} (hx : x ∈ bottom q E) : N x ∈ bottom q E := by
  constructor
  · apply mem_space.mpr
    rw [← mul_apply,← a.number_H,mul_apply,mem_space.mp hx.1,map_smul]
  have z : q x = 0 := hx.2
  have t := DFunLike.congr_fun a.lower x
  rw [comm,sub_apply,mul_apply,mul_apply,neg_apply,z,map_zero,zero_sub,neg_inj] at t
  exact t

theorem down {x : V} {k : ℤ} (hx : N x = (k:ℂ) • x) :
    N (q x) = ((k-1:ℤ):ℂ) • q x := by
  have t := DFunLike.congr_fun a.lower x
  rw [comm,sub_apply,mul_apply,mul_apply,neg_apply,hx,map_smul] at t
  rw [Int.cast_sub,Int.cast_one,sub_smul,one_smul,sub_eq_neg_add]
  exact sub_eq_iff_eq_add.mp t

theorem up {x : V} {k : ℤ} (hx : N x = ((k-1:ℤ):ℂ) • x) :
    N (star q x) = (k:ℂ) • star q x := by
  have t := DFunLike.congr_fun a.upper x
  rw [comm,sub_apply,mul_apply,mul_apply,hx,map_smul,Int.cast_sub,Int.cast_one,
    sub_smul,one_smul,sub_eq_iff_eq_add] at t
  rw [t]
  abel

theorem sector [FiniteDimensional ℂ V] (e : E ≠ 0) (k : ℤ) :
    sectorDim q N E k = bottomDim q N E k + bottomDim q N E (k-1) := by
  let S := ofCharge N (space q E) k
  have t : S.map q.toLinearMap = ofCharge N (bottom q E) (k-1) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨h,z⟩ := mem_charge.mp hv
      exact mem_charge.mpr ⟨⟨(preserve a.nil h).1,nil_apply a.nil _⟩,a.down z⟩
    · intro hx
      obtain ⟨h,z⟩ := mem_charge.mp hx
      refine ⟨(E:ℂ)⁻¹ • star q x,S.smul_mem _ (mem_charge.mpr
        ⟨(preserve a.nil h.1).2,a.up z⟩),?_⟩
      change q _ = _
      rw [map_smul,on_bottom h,inv_smul_smul₀ (by exact_mod_cast e)]
  have b : S ⊓ LinearMap.ker q.toLinearMap = ofCharge N (bottom q E) k := by
    unfold S ofCharge bottom
    rw [inf_assoc,inf_assoc,
      inf_comm (End.eigenspace _ _)]
  have y := Fracton.dim_map S q.toLinearMap
  rw [t,b] at y
  unfold Fracton.dim Fracton.size at y
  change finrank ℂ S = _ + _
  unfold bottomDim
  omega

end Ladder
end SmallCoupling
