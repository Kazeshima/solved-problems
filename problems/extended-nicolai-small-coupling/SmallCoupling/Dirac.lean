import SmallCoupling.Finite

/-! The self-adjoint Dirac pencil and the endomorphism controlling its zero. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open ContinuousLinearMap
open scoped InnerProductSpace

def dirac (a : Op V) := a + star a

theorem dirac_self (a : Op V) : star (dirac a) = dirac a := by
  rw [dirac,star_add,star_star,add_comm]

omit [CompleteSpace V] in
theorem ac_nil {a : Op V} (h : ac a a = 0) : a*a = 0 := by
  apply ContinuousLinearMap.ext
  exact nil_apply h

theorem dirac_sq {a : Op V} (h : ac a a = 0) : dirac a * dirac a = H a := by
  rw [dirac,add_mul,mul_add,mul_add,ac_nil h,ac_nil (ac_star_zero h),zero_add,add_zero]
  rfl

theorem dirac_energy {a : Op V} (h : ac a a = 0) (v : V) :
    ‖dirac a v‖^2 = energy a v := by
  rw [← ac_energy, ← H, ← dirac_sq h, mul_apply, ← adjoint_inner_left (dirac a),
    ← star_eq_adjoint,dirac_self]
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def D := dirac L.Q₀

def X := dirac L.U

def Y := (n:ℝ)⁻¹ • L.X

def T := L.Y * L.D

theorem U_nil_op : ac L.U L.U = 0 := by
  simp [U, ac_sum_left, ac_sum_right, L.xx]

theorem Q_nil (g : ℝ) : ac (L.Q g) (L.Q g) = 0 := by
  have a : ac L.Q₀ L.Q₀ = 0 := by simp [Q₀,ac_sum_left,ac_sum_right,L.qq]
  have b : ac L.U L.Q₀ = 0 := by simp [Q₀,U,ac_sum_left,ac_sum_right,L.xq]
  simp only [Q,ac_add_left,ac_add_right,ac_smul_left,ac_smul_right,a,b,
    ac_symm L.Q₀ L.U,L.U_nil_op,smul_zero,add_zero]

theorem pencil (g : ℝ) : dirac (L.Q g) = L.D + g • L.X := by
  simp only [Q,D,X,dirac,star_add,star_smul,star_trivial,smul_add]
  abel

theorem XX : L.X * L.X = (n:ℝ) • (1 : Op V) :=
  (dirac_sq L.U_nil_op).trans L.Uac

theorem XY : L.X * L.Y = 1 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Y,mul_smul_comm,L.XX,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem YX : L.Y * L.X = 1 := by
  rw [Y,smul_mul_assoc,← mul_smul_comm]
  exact L.XY

theorem XT : L.X * L.T = L.D := by rw [T,← mul_assoc,L.XY,one_mul]

theorem pencil_apply (g : ℝ) (v : V) :
    dirac (L.Q g) v = L.X (L.T v + g • v) := by
  rw [L.pencil, ← L.XT, add_apply, smul_apply, mul_apply, map_add, L.X.map_smul_of_tower]

theorem identity_energy (g : ℝ) (v : V) :
    ‖dirac (L.Q g) v‖^2 = energy (L.Q g) v := dirac_energy (L.Q_nil g) _

end Chain
end SmallCoupling
