import FiniteCoupling.Rigidity

/-! The projector for equal occupations of a pair of residual modes. -/

noncomputable section
namespace FiniteCoupling.Clifford
open Module LinearMap

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (F : Clifford V I)

def n (i : I) := F.c i * F.f i

def equalBits (i j : I) := F.n i * F.n j + (1-F.n i)*(1-F.n j)

theorem star_n (i : I) : star (F.n i) = F.n i := by
  simp [n,c]

theorem flip_n (i : I) : F.flip (F.n i) = 1 - F.n i := by
  have h := F.onSite i
  rw [n,map_mul,F.flip_c,F.flip_f,smul_mul_assoc,mul_smul_comm,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,c]
  exact eq_sub_iff_add_eq.mpr h

theorem n_even (i : I) : br (F.n i) F.parity = 0 := by
  rw [n,br_mul_odd,ac_swap _ F.parity,ac_swap _ F.parity,F.parity_c,F.parity_odd]
  simp

theorem n_self (i : I) : br (F.n i) (F.c i) = F.c i := by
  rw [n,br_mul_odd,F.cc,show ac (F.f i) (F.c i) = 1 from F.onSite i]
  simp

theorem n_other {i j : I} (h : i ≠ j) : br (F.n i) (F.c j) = 0 := by
  rw [n,br_mul_odd,F.cc,show ac (F.f i) (F.c j) = 0 from F.offSite _ _ h]
  simp

theorem n_comm (i j : I) : F.n i * F.n j = F.n j * F.n i := by
  by_cases h : i = j
  · rw [h]
  · have hc := (br_zero_iff _ _).mp (F.n_other h)
    have hf := congrArg star hc
    rw [star_mul,star_mul,F.star_n,c,star_star] at hf
    rw [show F.n j = F.c j * F.f j by rfl,← mul_assoc,hc,mul_assoc,← hf,← mul_assoc]

theorem eq_self (i j : I) : star (F.equalBits i j) = F.equalBits i j := by
  simp only [equalBits,star_add,star_sub,star_one,star_mul,F.star_n,sub_mul,mul_sub,
    mul_one,one_mul]
  rw [F.n_comm j i]

theorem eq_even (i j : I) : br (F.equalBits i j) F.parity = 0 := by
  have ha (a b t : Op V) : br (a+b) t = br a t + br b t := by unfold br; noncomm_ring
  have hs (a t : Op V) : br (1-a) t = -br a t := by unfold br; noncomm_ring
  rw [equalBits,ha,br_mul,br_mul,hs,hs,F.n_even,F.n_even]
  simp

theorem eq_flip (i j : I) : F.flip (F.equalBits i j) = F.equalBits i j := by
  simp only [equalBits,map_add,map_mul,map_sub,map_one,F.flip_n,sub_sub_cancel]
  exact add_comm _ _

theorem eq_comm {i j k : I} (hi : i ≠ k) (hj : j ≠ k) :
    br (F.equalBits i j) (F.c k) = 0 := by
  have h₁ := (br_zero_iff _ _).mp (F.n_other hi)
  have h₂ := (br_zero_iff _ _).mp (F.n_other hj)
  have h₃ : (1-F.n i) * F.c k = F.c k * (1-F.n i) := by
    rw [sub_mul,mul_sub,h₁,one_mul,mul_one]
  have h₄ : (1-F.n j) * F.c k = F.c k * (1-F.n j) := by
    rw [sub_mul,mul_sub,h₂,one_mul,mul_one]
  rw [br_zero_iff,equalBits,add_mul,mul_add,mul_assoc,mul_assoc _ (1-F.n j),
    h₂,h₄,← mul_assoc,← mul_assoc (1-F.n i),h₁,h₃,mul_assoc,mul_assoc]

theorem eq_comm_left {i j : I} (h : i ≠ j) :
    br (F.equalBits i j) (F.c i) = F.c i * F.n j - F.c i * (1-F.n j) := by
  have ha (a b t : Op V) : br (a+b) t = br a t + br b t := by unfold br; noncomm_ring
  have hs (a t : Op V) : br (1-a) t = -br a t := by unfold br; noncomm_ring
  rw [equalBits,ha,br_mul,br_mul,hs,hs,F.n_other h.symm,F.n_self,mul_zero,
    neg_zero,mul_zero,zero_add,zero_add,neg_mul]
  exact (sub_eq_add_neg _ _).symm

theorem eq_second {i j : I} (h : i ≠ j) :
    F.second (F.equalBits i j) i j = (2:ℂ) • (F.c i * F.c j) := by
  have hs (a b t : Op V) : ac (a-b) t = ac a t - ac b t := by unfold ac; noncomm_ring
  have hb (a t : Op V) : br (1-a) t = -br a t := by unfold br; noncomm_ring
  rw [second,F.eq_comm_left h,hs,ac_mul_right,ac_mul_right,hb,F.n_self,F.cc]
  simp [two_smul,sub_eq_add_neg]

theorem second_swap (T : Op V) (i j : I) :
    F.second T i j = -F.second T j i := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [second,second,ac_br,F.cc,br_zero]

theorem second_diag (T : Op V) (i : I) : F.second T i i = 0 := by
  have h := F.second_swap T i i
  have h₂ : (2:ℂ) • F.second T i i = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem eq_second_else {i j k l : I} (hi : i ≠ k) (hj : j ≠ k) :
    F.second (F.equalBits i j) k l = 0 := by
  rw [second,F.eq_comm hi hj,ac_swap,ac_zero]

end FiniteCoupling.Clifford
