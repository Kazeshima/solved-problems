import FiniteCoupling.Sector
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A semilinear square equal to a negative scalar forces even complex
dimension. This treats self-paired charge sectors in the Kramers case. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem kramers {e : ℝ} (he : 0 < e) (J : W →ₛₗ[starRingEnd ℂ] W)
    (hj : ∀ x, J (J x) = (-e:ℂ) • x) : Even (finrank ℂ W) := by
  let n := finrank ℂ W
  let b := finBasis ℂ W
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => b.repr (J (b j)) i
  have hh : M * (starRingEnd ℂ).mapMatrix M = (-e:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    have h := congrArg (fun z => b.coord i (J z)) (b.sum_repr (J (b j)))
    simp only [map_sum,map_smulₛₗ,map_smul,smul_eq_mul,hj,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply] at h
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    simpa [M,eq_comm,mul_comm] using h
  have hm := congrArg Matrix.det hh
  rw [Matrix.det_mul,← RingHom.map_det,Matrix.det_smul,Matrix.det_one,mul_one,
    Fintype.card_fin] at hm
  have hnon : 0 ≤ (-e)^n := by
    have h := congrArg Complex.re hm
    simp only [Complex.mul_conj,Complex.ofReal_re] at h
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,Complex.ofReal_re] at h
    exact h ▸ Complex.normSq_nonneg _
  by_contra hn
  have hodd : Odd n := Nat.not_even_iff_odd.mp hn
  exact (not_lt_of_ge hnon) (hodd.pow_neg (neg_lt_zero.mpr he))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q : Op V}

/-- A particle–hole operation defined with opposite signs for c and d. -/
structure Kramers (q : Op V) where
  C : V →ₛₗ[starRingEnd ℂ] V
  neg : ∀ x, C (C x) = -x
  swap : ∀ x, C (q x) = star q (C x)
  back : ∀ x, C (star q x) = q (C x)

namespace Kramers
variable (s : Kramers q)

theorem carries {e : ℝ} {x : V} (hx : x ∈ Level (ham q) e) :
    s.C x ∈ Level (ham q) e := by
  have h := congrArg s.C (mem_level.mp hx)
  rw [map_smulₛₗ,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal] at h
  rw [mem_level,← h,ham]
  simp [s.swap,s.back,add_comm]

def partner (hn : q*q = 0) (e : ℝ) :
    ↥(Level (ham q) e ⊓ ker q) →ₛₗ[starRingEnd ℂ] ↥(Level (ham q) e ⊓ ker q) where
  toFun x := ⟨q (s.C x.val),(preserve hn (s.carries x.property.1)).1,nil_apply hn _⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' t x := by apply Subtype.ext; simp

include s in
theorem divisible (hn : q*q = 0) {e : ℝ} (he : 0 < e) :
    4 ∣ finrank ℂ (Level (ham q) e) := by
  have hj (x) : s.partner hn e (s.partner hn e x) = (-e:ℂ) • x := by
    apply Subtype.ext
    change q (s.C (q (s.C x.val))) = (-e:ℂ) • x.val
    have hz : q x.val = 0 := x.property.2
    have hl : ham q x.val = (e:ℂ) • x.val := mem_level.mp x.property.1
    change star q (q x.val) + q (star q x.val) = _ at hl
    rw [hz,map_zero,zero_add] at hl
    rw [s.swap,s.neg,map_neg,map_neg,hl,neg_smul]
  obtain ⟨m,hm⟩ := kramers he (s.partner hn e) hj
  rw [doublets hn he.ne',hm]
  exact ⟨m,by omega⟩

end Kramers
end FiniteCoupling
