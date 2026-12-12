import SmallCoupling.Fitting

/-! The first three Laurent coefficients via an exact polynomial identity. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

def B := L.spectralPart * L.Y

def A := -(L.T * L.B)

def C := L.T * L.partialInverse * L.Y

def residual := L.X * L.C

def expansion (g : ℝ) := L.A + g • L.B + g^2 • L.C

theorem D_A : L.D * L.A = 0 := by
  rw [A, ← L.XT, mul_neg,mul_assoc,← mul_assoc L.T,← pow_two,B,← mul_assoc (L.T^2),
    L.null_part,zero_mul,mul_zero,neg_zero]

theorem next_B : L.D * L.B + L.X * L.A = 0 := by
  rw [A,← L.XT,mul_neg,mul_assoc,add_neg_cancel]

theorem next_C : L.D * L.C + L.X * L.B = 1 := by
  rw [B,C,← L.XT,mul_assoc L.X L.T,← mul_assoc L.T,← mul_assoc L.T,← pow_two,
    spectralPart,sub_mul,one_mul,mul_sub]
  rw [add_sub_cancel, L.XY]

theorem expansion_identity (g : ℝ) :
    dirac (L.Q g) * L.expansion g = g^2 • (1 + g • L.residual) := by
  rw [L.pencil,expansion]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,L.D_A,
    residual,smul_smul]
  rw [← L.next_C,smul_add]
  have e : L.X * L.A = -(L.D * L.B) := eq_neg_of_add_eq_zero_right L.next_B
  rw [e,smul_neg,← pow_two]
  abel

theorem adj_expansion (g : ℝ) :
    star (L.expansion g) * dirac (L.Q g) = g^2 • (1 + g • star L.residual) := by
  have t := congrArg star (L.expansion_identity g)
  simpa only [star_mul,dirac_self,star_smul,star_trivial,star_add,star_one] using t

theorem limit_expansion :
    Filter.Tendsto L.expansion (nhdsWithin 0 {0}ᶜ) (nhds L.A) := by
  have d : Continuous L.expansion := by unfold expansion; fun_prop
  simpa only [expansion,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero] using
    (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

end Chain
end SmallCoupling
