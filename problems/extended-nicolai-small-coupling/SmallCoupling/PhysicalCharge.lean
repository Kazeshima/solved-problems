import SmallCoupling.Quarter

/-! The charge reduction from the physical site operators, with all particle numbers retained. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (P : Chain n V)

abbrev number := P.modes.number

theorem ladder (g : ℝ) : Ladder (P.physical g) P.number (2*n) := by
  refine ⟨⟨P.modes.number_self,?_⟩,?_,?_⟩
  · intro x hx z hz
    obtain ⟨k,d,e⟩ := P.modes.count_eigen hx Finset.univ hz
    exact ⟨k,by simpa [Fintype.card_sum,ZMod.card,two_mul] using d,e⟩
  · rw [P.physical_eq]
    exact P.holes.Q_nil g
  have x (i : ZMod n) : comm P.number (P.x i) = -P.x i := P.modes.number_mode (.inl i)
  have h (i : ZMod n) : comm P.number (star (P.h i)) = star (P.h i) :=
    P.modes.number_star (.inr i)
  rw [physical,comm_sum_right,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have f (a b : Op V) : comm P.number (a+b) = comm P.number a + comm P.number b := by
    unfold comm
    noncomm_ring
  rw [f,comm_rsmul,comm_mul,comm_mul,x,x,h,smul_neg]
  noncomm_ring

variable {C : Op V} (t : P.holes.Twist Finset.univ C)
include t

theorem flip_Q (g : ℝ) : C*P.physical g = star (P.physical g)*C := by
  have u : C*P.holes.U = star P.holes.U*C := by
    rw [U,Finset.mul_sum,star_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl t.first
  rw [P.physical_eq,Q,mul_add,P.holes.turn_cubic t,mul_smul_comm,u,star_add,star_smul,
    star_trivial g,add_mul,smul_mul_assoc]

theorem flip_mode (i : ZMod n ⊕ ZMod n) :
    C*P.modes.occupied i = C - P.modes.occupied i*C := by
  let a := P.modes.m i
  have s : C*a = star a*C ∨ C*a = -star a*C := by
    cases i with
    | inl i => exact Or.inl (t.first i (Finset.mem_univ _))
    | inr i =>
      have u := conjugate_star t.self t.square (t.second i (Finset.mem_univ _))
      right
      change C*P.h i = -star (P.h i)*C
      rw [neg_mul,← neg_eq_iff_eq_neg]
      simpa only [holes,star_neg,star_star,mul_neg,neg_mul,neg_neg,neg_inj] using u
  have d : a*star a = 1 - star a*a := eq_sub_iff_add_eq.mpr (P.modes.same i)
  change C*(star a*a) = C - star a*a*C
  rcases s with u|u
  · rw [← mul_assoc,conjugate_star t.self t.square u,star_star,mul_assoc,u,← mul_assoc,d,
      sub_mul,one_mul]
  rw [← mul_assoc,conjugate_star t.self t.square u,star_neg,star_star,mul_assoc,u,
    neg_mul,neg_mul,mul_neg,neg_neg,← mul_assoc,d,sub_mul,one_mul]

theorem flip_number :
    P.number*C = ((2*n:ℕ):ℂ) • C - C*P.number := by
  have u : C*P.number = ((2*n:ℕ):ℂ) • C - P.number*C := by
    simp only [number,Modes.number,Finset.mul_sum,P.flip_mode t,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_sum,ZMod.card,two_mul,Nat.cast_smul_eq_nsmul,
      Finset.sum_mul]
  rw [u,sub_sub_cancel]

theorem charged (g : ℝ) : Conjugated (P.physical g) P.number C (2*n) := by
  let q := P.physical g
  have h : C*q = star q*C := P.flip_Q t g
  have c := conjugate_star t.self t.square h
  rw [star_star] at c
  refine ⟨P.ladder g,P.flip_number t,?_,?_⟩
  · change C*H q = H q*C
    rw [H,ac,mul_add,← mul_assoc,← mul_assoc,h,c,
      mul_assoc,mul_assoc q,c,h,add_mul,mul_assoc,mul_assoc (star q),add_comm]
  change q*C*(q*C) = q*star q
  rw [mul_assoc,← mul_assoc C,h,mul_assoc _ C,t.square,mul_one]

omit t in
theorem physical_quarter [FiniteDimensional ℂ V] (g : ℝ) {E : ℝ} (e : E ≠ 0) :
    finrank ℂ (space (P.physical g) E) =
      4 * alternate (sectorDim (P.physical g) P.number E) n := by
  obtain ⟨C,c⟩ := P.holes.twist Finset.univ
  exact (P.charged c g).quarter e

end Chain
end SmallCoupling
