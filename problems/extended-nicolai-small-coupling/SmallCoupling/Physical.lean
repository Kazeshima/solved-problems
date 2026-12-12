import SmallCoupling.Quartic

/-! Return to the periodic odd/even site convention of Sannomiya, Katsura and Nakayama. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

namespace Chain

variable {n : ℕ} [NeZero n] (P : Chain n V)

/-- Read the two families directly as physical odd-site and even-site
annihilators. Cell labels start at zero. -/
def physical (g : ℝ) : Op V :=
  ∑ i, (g • P.x i + P.x i * star (P.h i) * P.x (i+1))

/-- The signed particle-hole transformation on the even sites. -/
def holes : Chain n V where
  x := P.x
  h i := -star (P.h i)
  xx := P.xx
  hh i j := by
    simpa [ac] using ac_star_zero (P.hh i j)
  xh i j := by
    simp only [ac, neg_mul, mul_neg]
    exact (neg_add _ _).symm.trans (((congrArg Neg.neg (P.xhd i j)).trans neg_zero))
  xd := P.xd
  hd i j := by
    rw [star_neg, star_star]
    simp only [ac, neg_mul, mul_neg, neg_neg]
    exact (ac_symm _ _).trans ((P.hd j i).trans (by simp only [eq_comm (a := j) (b := i)]))
  xhd i j := by
    rw [star_neg, star_star]
    simp only [ac, neg_mul, mul_neg]
    exact (neg_add _ _).symm.trans (((congrArg Neg.neg (P.xh i j)).trans neg_zero))

theorem physical_eq (g : ℝ) : P.physical g = P.holes.Q g := by
  rw [physical, Finset.sum_add_distrib, Q, Q₀, U, Finset.smul_sum, add_comm]
  apply congrArg (· + ∑ i, g • P.x i)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (P.h i) * P.x (i+1) = -(P.x (i+1) * star (P.h i)) :=
    eq_neg_iff_add_eq_zero.mpr ((ac_symm _ _).trans (P.xhd _ _))
  change P.x i * star (P.h i) * P.x (i+1) =
    P.x i * P.x (i+1) * (-star (P.h i))
  rw [mul_assoc, h, mul_neg, mul_neg, mul_assoc]

/-- Full-Hilbert-space ground energy. The parameter n counts two-site cells. -/
theorem physical_quartic [FiniteDimensional ℂ V] [Nontrivial V]
    (hn : 2 ≤ n) (g : ℝ) :
    ∃ e, Ground (P.physical g) e ∧
      (n:ℝ)*g^4 / (10*(|g|+4)^2) ≤ e ∧ e ≤ 83000000 * n * g^4 := by
  rw [P.physical_eq]
  obtain ⟨e,h⟩ := ground_exists (P.holes.Q g)
  exact ⟨e,h,P.holes.quartic hn g e h⟩

end Chain
end SmallCoupling
