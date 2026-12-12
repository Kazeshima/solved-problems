import FiniteCoupling.Corner
import FiniteCoupling.Extract

/-! Reconstruction of the projected operator from the residual edge
coefficients of the supercharge. Each left–right pair has its own active
annihilator, with the Fourier coefficient included in the operator. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V W I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

def twice (q x y : Op V) := br (ac q (star x)) (star y)

structure Cubic (F : Clifford W (Free I J))
    (E : W →ₗ[ℂ] V) (q : Op V) where
  free : Free I J → Op V
  lift : ∀ i, Lift E (F.f i) (free i)
  anti : ∀ i, ac q (free i) = 0
  empty : ∀ i, twice q (free none) (free i) = 0
  first : ∀ i j, twice q (free (left i)) (free (left j)) = 0
  other : ∀ i j, twice q (free (right i)) (free (right j)) = 0
  active : I → J → Op V
  both : ∀ i j, twice q (free (left i)) (free (right j)) = -active i j
  totalParity : Op V
  parity : Lift E F.parity totalParity
  parity_star : star totalParity = totalParity
  odd : ac totalParity q = 0
  flip : Op V →+* Op V
  respect : ∀ a, F.flip (cut E a) = cut E (flip a)
  swap : flip q = Complex.I • star q
  conjugate : flip (star q) = (-Complex.I) • q

structure Edges (F : Clifford W (Free I J)) (w : I → J → ℝ)
    (E : W →ₗ[ℂ] V) (q : Op V) extends Cubic F E q where
  contract : ∀ i j, cut E (ac q (star (active i j))) =
    (2*(w i j:ℂ)) • (F.f (left i) * F.f (right j))

namespace Edges
variable {F : Clifford W (Free I J)} {w : I → J → ℝ}
  {E : W →ₗ[ℂ] V} {q : Op V} (h : Edges F w E q)
include h

theorem flip_ham : F.flip (cut E (ham q)) = cut E (ham q) := by
  rw [h.respect,ham,map_add,map_mul,map_mul,h.swap,h.conjugate,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,one_smul,add_comm]

theorem even : br (cut E (ham q)) F.parity = 0 := by
  have ho : ac (star q) h.totalParity = 0 := by
    rw [ac_swap,← h.parity_star,← star_ac,h.odd,star_zero]
  have ho' : ac q h.totalParity = 0 := by rw [ac_swap,h.odd]
  rw [h.parity.br_cut,show ham q = ac (star q) q from rfl,br_ac,ho,ho',br_zero,
    br_zero,add_zero,cut_zero]

theorem second (i j : Free I J) :
    F.second (cut E (ham q)) i j =
      cut E (ac (star q) (twice q (h.free i) (h.free j))) := by
  rw [Clifford.second,Clifford.c,Clifford.c,(h.lift i).dagger.br_cut,
    (h.lift j).dagger.ac_cut,derivative_ham _ _ _ (h.anti i) (h.anti j)]
  rfl

theorem derivatives : F.Derivatives w (cut E (ham q)) := by
  refine ⟨?_,h.even,h.flip_ham,?_,?_,?_,?_⟩
  · rw [cut_star,ham]
    simp
  · intro i
    rw [h.second,h.empty,ac_zero,cut_zero]
  · intro i j
    rw [h.second,h.first,ac_zero,cut_zero]
  · intro i j
    rw [h.second,h.other,ac_zero,cut_zero]
  · intro i j
    have hc := congrArg star (h.contract i j)
    rw [cut_star,star_ac,star_star,star_smul,star_mul (F.f (left i)) (F.f (right j))] at hc
    rw [h.second,h.both,ac_neg_right,cut_neg,hc]
    have hn := (ac_zero_iff _ _).mp (F.cc (right j) (left i))
    rw [Clifford.c,Clifford.c] at hn ⊢
    rw [hn,smul_neg,neg_neg]
    simp

theorem extract [Fintype I] [Fintype J] :
    ∃ t : ℝ, cut E (ham q) = (t:ℂ) • (1 : Op W) + F.interaction w :=
  h.derivatives.extract

end Edges
end FiniteCoupling
