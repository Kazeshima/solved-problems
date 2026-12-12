import FiniteCoupling.Quartet

/-! A local CAR derivative excludes zero energy at every nonzero coupling. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q : Op V}

/-- In the site model u is one creation operator. The remainder is a
linear combination of quadratic annihilators, hence nilpotent. -/
structure LocalDerivative (q : Op V) where
  u : Op V
  K : Op V
  g : ℂ
  nonzero : g ≠ 0
  nil : q*q = 0
  derivative : q*u + u*q = g • 1 + K
  finite : IsNilpotent K

namespace LocalDerivative
variable (s : LocalDerivative q)
include s

omit [FiniteDimensional ℂ V] in
theorem iterate {x : V} (hx : q x = 0) (n : ℕ) :
    ∃ y, (s.K^n) x = (-s.g)^n • x + q y := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    have hc : q ((s.K^n) x) = 0 := by rw [hy,map_add,map_smul,hx,nil_apply s.nil]; simp
    have he := DFunLike.congr_fun s.derivative ((s.K^n) x)
    simp only [add_apply,End.mul_apply,smul_apply,End.one_apply,hc,map_zero,add_zero] at he
    refine ⟨s.u ((s.K^n) x) - s.g • y,?_⟩
    rw [pow_succ',End.mul_apply,eq_sub_iff_add_eq'.mpr he.symm,map_sub,map_smul]
    rw [hy,pow_succ']
    module

theorem positive (x : V) (hne : x ≠ 0) : 0 < form (ham q) x := by
  rw [form_ham]
  by_contra! h
  have hx : q x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖star q x‖])
  have hy : star q x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q x‖])
  obtain ⟨n,hn⟩ := s.finite
  obtain ⟨y,hz⟩ := s.iterate hx n
  rw [hn,zero_apply] at hz
  have hd := congrArg (fun z => ⟪x,z⟫_ℂ) hz
  simp only [inner_zero_right,inner_add_right,inner_smul_right,
    ← adjoint_inner_left,← star_eq_adjoint,hy,inner_zero_left,add_zero] at hd
  exact (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr s.nonzero))
    (mt inner_self_eq_zero.mp hne)) hd.symm

end LocalDerivative
end FiniteCoupling
