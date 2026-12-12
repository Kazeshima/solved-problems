import SmallCoupling.Metric

/-! A short local anticommutator for the square of the coupling. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

namespace Chain

variable {n : ℕ} (L : Chain n V)

theorem hx (i j : ZMod n) : ac (L.h i) (L.x j) = 0 := by rw [ac_symm, L.xh]

theorem hxd (i j : ZMod n) : ac (L.h i) (star (L.x j)) = 0 := by
  simpa only [star_star] using ac_star_zero (by rw [ac_symm, L.xhd] :
    ac (star (L.h i)) (L.x j) = 0)

theorem charge_x (i j : ZMod n) : comm (L.charge i) (L.x j) =
    if i = j then -L.x j else 0 := by
  simp only [charge, comm_sub, px, ph, comm_ac, L.xx, L.hx,
    ac_symm (star _) (L.x _), L.xd, L.xhd, mul_zero, zero_mul, sub_zero, zero_sub]
  by_cases h : i = j
  · subst j
    simp
  simp [h, Ne.symm h]

theorem charge_h (i j : ZMod n) : comm (L.charge i) (L.h j) =
    (if i = j then L.h j else 0) + (if i = j+1 then L.h j else 0) := by
  simp only [charge, comm_sub, px, ph, comm_ac, L.xh, L.hh,
    ac_symm (star _) (L.h _), L.hd, L.hxd, mul_zero, zero_mul, sub_zero, zero_sub]
  have z : j = i-1 ↔ i = j+1 := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [z, eq_comm (a := j) (b := i)]
  split_ifs with h h' <;> simp_all

theorem charge_q (i j : ZMod n) : comm (L.charge i) (L.q j) = 0 := by
  rw [q, comm_mul, comm_mul, L.charge_h, L.charge_x, L.charge_x]
  split_ifs <;> noncomm_ring

variable [NeZero n]

theorem charge_Q₀ (i : ZMod n) : comm (L.charge i) L.Q₀ = 0 := by
  simp [Q₀, comm_sum_right, L.charge_q]

theorem charge_U (i : ZMod n) : comm (L.charge i) L.U = -L.x i := by
  simp [U, comm_sum_right, L.charge_x]

theorem uh (i : ZMod n) : ac L.U (L.h i) = 0 := by
  simp [U, ac_sum_left, L.xh]

omit [NeZero n] in
theorem qh (i j : ZMod n) : ac (L.q i) (L.h j) = 0 := by
  simp [q, ac_triple, L.xh, L.hh]

theorem Q₀h (i : ZMod n) : ac L.Q₀ (L.h i) = 0 := by
  simp [Q₀, ac_sum_left, L.qh]

theorem Q₀S₀ : ac L.Q₀ L.S₀ = 0 := by
  simp [S₀, ac_sum_right, ac_comm, L.Q₀h, comm_skew L.Q₀, diff, comm_sub, L.charge_Q₀]

theorem US₀ : ac L.U L.S₀ = ∑ i, (L.x i - L.x (i+1))*L.h i := by
  simp only [S₀, ac_sum_right, ac_comm, L.uh, mul_zero, add_zero, comm_skew L.U,
    diff, comm_sub, L.charge_U]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  abel

theorem Uac : ac L.U (star L.U) = (n:ℝ) • (1 : Op V) := by
  simp [U, star_sum, ac_sum_left, ac_sum_right, L.xd, ZMod.card, Nat.cast_smul_eq_nsmul]

theorem qU (i : ZMod n) : ac (L.q i) (star L.U) =
    (L.x (i+1) - L.x i)*L.h i := by
  simp only [U, q, ac_triple, star_sum, ac_sum_right, L.hxd, L.xd,
    mul_zero, zero_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp
  noncomm_ring

theorem cross : ac L.Q₀ (star L.U) = -ac L.U L.S₀ := by
  rw [L.US₀, Q₀, ac_sum_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [L.qU, ← neg_mul, neg_sub]

/-- Summing the local identity avoids a term of degree three in the inverse. -/
theorem contraction (g : ℝ) :
    ac (L.Q g) (L.S g) = ((n:ℝ)*g^2) • (1 : Op V) := by
  simp only [Q, S, ac_add_left, ac_add_right, ac_smul_left, ac_smul_right,
    L.Q₀S₀, L.cross, L.Uac, smul_neg, smul_add, zero_add]
  rw [← add_assoc, add_neg_cancel, zero_add, smul_smul, smul_smul]
  congr 1
  ring

end Chain
end SmallCoupling
