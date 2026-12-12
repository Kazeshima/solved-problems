import SmallCoupling.Basic

/-! Commutator identities and finite sums. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

omit [CompleteSpace V] in
theorem ac_symm (a b : Op V) : ac a b = ac b a := add_comm _ _

section Elementary

omit [CompleteSpace V]
variable (a b c d : Op V)

theorem ac_add_left : ac (a+b) c = ac a c + ac b c := by unfold ac; noncomm_ring

theorem ac_add_right : ac a (b+c) = ac a b + ac a c := by unfold ac; noncomm_ring

theorem ac_smul_left (r : ℝ) : ac (r • a) b = r • ac a b := by
  simp only [ac, smul_mul_assoc, mul_smul_comm, smul_add]

theorem ac_smul_right (r : ℝ) : ac a (r • b) = r • ac a b := by
  simp only [ac, smul_mul_assoc, mul_smul_comm, smul_add]

theorem ac_triple : ac (a*b*c) d =
    a*b*ac c d - a*ac b d*c + ac a d*b*c := by unfold ac; noncomm_ring

theorem ac_comm : ac a (b*c) = comm a b * c + b * ac a c := by
  unfold ac comm
  noncomm_ring

theorem comm_mul : comm a (b*c) = comm a b * c + b * comm a c := by
  unfold comm
  noncomm_ring

theorem comm_sub : comm (a-b) c = comm a c - comm b c := by unfold comm; noncomm_ring

theorem comm_skew : comm a b = -comm b a := by unfold comm; noncomm_ring

theorem comm_ac : comm (a*b) c = a * ac b c - ac a c * b := by
  unfold ac comm
  noncomm_ring

variable {ι : Type} [Fintype ι] (f : ι → Op V)

theorem ac_sum_left : ac (∑ i, f i) a = ∑ i, ac (f i) a := by
  simp only [ac, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem ac_sum_right : ac a (∑ i, f i) = ∑ i, ac a (f i) := by
  simp only [ac, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem comm_sum_left : comm (∑ i, f i) a = ∑ i, comm (f i) a := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem comm_sum_right : comm a (∑ i, f i) = ∑ i, comm a (f i) := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

end Elementary

theorem ac_star (a b : Op V) : ac (star a) (star b) = star (ac a b) := by
  rw [ac, ac, star_add, star_mul, star_mul, add_comm]

theorem ac_star_zero {a b : Op V} (h : ac a b = 0) : ac (star a) (star b) = 0 := by
  rw [ac_star, h, star_zero]

end SmallCoupling
