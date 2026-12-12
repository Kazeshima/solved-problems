import SmallCoupling.Twist

/-! Two commuting involutions interchange the supercharge and its adjoint with opposite signs. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

structure ParticleHole (q C B : Op V) : Prop where
  c : star C = C
  b : star B = B
  cc : C*C = 1
  bb : B*B = 1
  cb : C*B = B*C
  cq : C*q = star q*C
  bq : B*q = -star q*B

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

omit [NeZero n] in
theorem reverse_q (i : ZMod n) :
    star (L.q i) = -(star (L.x i) * star (L.x (i+1)) * star (L.h i)) := by
  rw [q,star_mul,star_mul,← mul_assoc,ac_neg_iff.mp (ac_star_zero (L.hx i (i+1))),
    neg_mul,mul_assoc,ac_neg_iff.mp (ac_star_zero (L.hx i i)),mul_neg,neg_neg,
    ← mul_assoc,ac_neg_iff.mp (ac_star_zero (L.xx (i+1) i)),neg_mul]

theorem turn_cubic {A : Op V} (h : L.Twist Finset.univ A) : A*L.Q₀ = star L.Q₀*A := by
  rw [Q₀,Finset.mul_sum,star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.reverse_q,q,← mul_assoc,← mul_assoc,h.first _ (Finset.mem_univ _),
    mul_assoc _ A,h.first _ (Finset.mem_univ _),mul_assoc _ (star (L.x (i+1))*A),mul_assoc _ A,h.second _ (Finset.mem_univ _)]
  noncomm_ring

theorem swap_cubic {B : Op V} (h : L.exchanged.Twist Finset.univ B) :
    B*L.Q₀ = -star L.Q₀*B := by
  have x (i : ZMod n) : B*L.x i = -star (L.x i)*B := h.second i (Finset.mem_univ _)
  have f (i : ZMod n) : B*L.h i = star (L.h i)*B := h.first i (Finset.mem_univ _)
  rw [Q₀,Finset.mul_sum,star_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.reverse_q,q,← mul_assoc,← mul_assoc,x,mul_assoc _ B,x,mul_assoc _ (-star (L.x (i+1))*B),mul_assoc _ B,f]
  noncomm_ring

theorem particle_hole (g : ℝ) : ∃ C B, ParticleHole (L.Q g) C B := by
  obtain ⟨C,c⟩ := L.twist Finset.univ
  obtain ⟨B,b⟩ := L.exchanged.twist Finset.univ
  refine ⟨C,B,c.self,b.self,c.square,b.square,?_,?_,?_⟩
  · apply b.central
    intro i hi
    change C*axis (L.h i) (L.x i) = axis (L.h i) (L.x i)*C
    rw [conjugate_axis c.self c.square (c.second i hi) (c.first i hi)]
    simp [axis,sub_eq_add_neg,add_comm]
  · have u : C*L.U = star L.U*C := by
      rw [U,Finset.mul_sum,star_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl c.first
    rw [Q,mul_add,L.turn_cubic c,mul_smul_comm,u,star_add,star_smul,star_trivial g,
      add_mul,smul_mul_assoc]
  · have u : B*L.U = -star L.U*B := by
      rw [U,Finset.mul_sum,star_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
      exact Finset.sum_congr rfl b.second
    rw [Q,mul_add,L.swap_cubic b,mul_smul_comm,u,star_add,star_smul,star_trivial g]
    simp only [neg_mul,add_mul,smul_mul_assoc,neg_add,smul_neg]

end Chain
end SmallCoupling
