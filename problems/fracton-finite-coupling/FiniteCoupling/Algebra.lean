import FiniteCoupling.Basic
import Mathlib.Tactic.LinearCombination

/-! Two derivatives of an even operator recover its quadratic and quartic
creation terms. We use only identities in the endomorphism algebra. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def br (x y : Op V) := x*y-y*x
def ac (x y : Op V) := x*y+y*x

theorem ac_swap (x y : Op V) : ac x y = ac y x := add_comm _ _

theorem br_neg_swap (x y : Op V) : br x y = -br y x := by
  rw [br,br,neg_sub]

theorem br_scalar (x : Op V) (t : ℂ) : br x (t • 1) = 0 := by
  simp [br,mul_smul_comm,smul_mul_assoc]

theorem ac_scalar_left (x y : Op V) (t : ℂ) : ac (t • x) y = t • ac x y := by
  simp only [ac,smul_add,mul_smul_comm,smul_mul_assoc]

theorem ac_scalar_right (x y : Op V) (t : ℂ) : ac x (t • y) = t • ac x y := by
  rw [ac_swap,ac_scalar_left,ac_swap]

theorem br_scalar_right (x y : Op V) (t : ℂ) : br x (t • y) = t • br x y := by
  simp only [br,smul_sub,mul_smul_comm,smul_mul_assoc]

theorem ac_br (a b c : Op V) :
    ac (br a b) c + ac (br a c) b = br a (ac b c) := by
  unfold br ac
  noncomm_ring

theorem br_ac (a b c : Op V) :
    br (ac a b) c = br a (ac b c) + br b (ac a c) := by
  unfold br ac
  noncomm_ring

theorem br_mul (a b c : Op V) :
    br (a*b) c = a * br b c + br a c * b := by
  unfold br
  noncomm_ring

theorem br_mul_odd (a b c : Op V) :
    br (a*b) c = a * ac b c - ac a c * b := by
  unfold br ac
  noncomm_ring

theorem ac_mul_left (a b c : Op V) :
    ac (a*b) c = a * ac b c - br a c * b := by
  unfold br ac
  noncomm_ring

theorem ac_mul_right (a b c : Op V) :
    ac (a*b) c = a * br b c + ac a c * b := by
  unfold br ac
  noncomm_ring

theorem br_zero (a : Op V) : br a 0 = 0 := by simp [br]

theorem ac_zero (a : Op V) : ac a 0 = 0 := by simp [ac]

theorem ac_neg (a b : Op V) : ac (-a) b = -ac a b := by
  unfold ac
  rw [neg_mul,mul_neg,neg_add]

theorem ac_neg_right (a b : Op V) : ac a (-b) = -ac a b := by
  rw [ac_swap,ac_neg,ac_swap]

theorem ac_zero_iff (a b : Op V) : ac a b = 0 ↔ a*b = -(b*a) := by
  rw [ac,eq_neg_iff_add_eq_zero]

theorem br_zero_iff (a b : Op V) : br a b = 0 ↔ a*b = b*a := sub_eq_zero

variable [FiniteDimensional ℂ V]

theorem star_br (a b : Op V) : star (br a b) = -br (star a) (star b) := by
  simp [br]

theorem star_ac (a b : Op V) : star (ac a b) = ac (star a) (star b) := by
  simp [ac,add_comm]

/-- Endomorphisms commuting with both halves of an irreducible CAR family are scalar. -/
structure Clifford (V I : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] where
  f : I → Op V
  ff : ∀ i j, ac (f i) (f j) = 0
  onSite : ∀ i, ac (f i) (star (f i)) = 1
  offSite : ∀ i j, i ≠ j → ac (f i) (star (f j)) = 0
  scalar : ∀ T : Op V, (∀ i, br T (f i) = 0) → (∀ i, br T (star (f i)) = 0) →
    ∃ t : ℂ, T = t • 1
  parity : Op V
  parity_sq : parity * parity = 1
  parity_star : star parity = parity
  parity_odd : ∀ i, ac parity (f i) = 0
  flip : Op V →+* Op V
  flip_scalar : ∀ (t : ℂ) a, flip (t • a) = star t • flip a
  flip_f : ∀ i, flip (f i) = Complex.I • star (f i)
  flip_star : ∀ a, flip (star a) = star (flip a)

namespace Clifford
variable {I : Type} (F : Clifford V I)

def c (i : I) := star (F.f i)

theorem cc (i j : I) : ac (F.c i) (F.c j) = 0 := by
  rw [c,c,← star_ac,F.ff,star_zero]

theorem fc (i j : I) : ∃ t : ℂ, ac (F.f i) (F.c j) = t • 1 := by
  by_cases e : i = j
  · subst j; exact ⟨1,by rw [c,F.onSite,one_smul]⟩
  · exact ⟨0,by rw [c,F.offSite i j e,zero_smul]⟩

theorem cf (i j : I) : ∃ t : ℂ, ac (F.c i) (F.f j) = t • 1 := by
  rw [ac_swap]
  exact F.fc j i

theorem parity_c (i : I) : ac F.parity (F.c i) = 0 := by
  have h := congrArg star (F.parity_odd i)
  rw [star_ac,F.parity_star,star_zero] at h
  exact h

theorem flip_c (i : I) : F.flip (F.c i) = (-Complex.I) • F.f i := by
  rw [c,F.flip_star,F.flip_f,star_smul,star_star]
  simp

end Clifford
end FiniteCoupling
