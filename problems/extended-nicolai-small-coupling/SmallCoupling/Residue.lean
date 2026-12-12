import SmallCoupling.Rank

/-! The leading residue is self-adjoint. Its range carries the effective second-order pencil. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem star_D : star L.D = L.D := dirac_self _

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem star_X : star L.X = L.X := dirac_self _

theorem A_formula : L.A = -(star L.B * L.D * L.B) := by
  have t := congrArg star L.next_C
  rw [star_add,star_mul,star_mul,L.star_D,L.star_X,star_one] at t
  calc
    L.A = (star L.C * L.D + star L.B * L.X) * L.A := by rw [t,one_mul]
    _ = _ := by
      rw [add_mul,mul_assoc,L.D_A,mul_zero,zero_add,mul_assoc,
        eq_neg_of_add_eq_zero_right L.next_B,mul_neg,mul_assoc]

theorem star_A : star L.A = L.A := by
  rw [L.A_formula,star_neg,star_mul,star_mul,L.star_D,star_star,mul_assoc]

theorem residue_inverse {w : V} (h : L.T (L.T w) = 0) : L.A (L.X w) = -L.T w := by
  have d : (L.T^2) w = 0 := by rw [pow_two]; exact h
  rw [A,neg_apply,mul_apply,B,mul_apply,← mul_apply L.Y L.X,L.YX,one_apply,
    L.identity_on_kernel d]

theorem residue_injective {v : V} (hv : v ∈ LinearMap.range L.A.toLinearMap)
    (h : L.A v = 0) : v = 0 := by
  obtain ⟨w,rfl⟩ := hv
  change L.A (L.A w) = 0 at h
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner (𝕜 := ℂ) (L.A w) (L.A w) = 0
  rw [← adjoint_inner_right L.A w,← star_eq_adjoint,L.star_A,h,inner_zero_right]

end Chain
end SmallCoupling
