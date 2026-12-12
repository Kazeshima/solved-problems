import FiniteCoupling.Covariant

/-! Derivation of the contracted edge formula. The two qualitative inputs
are the CAR of the active partners and their nonzero horizontal momentum. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V W I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {F : Clifford W (Free I J)} {w : I → J → ℝ}
  {E : W →ₗ[ℂ] V} {q : Op V}

structure Momentum (F : Clifford W (Free I J)) (w : I → J → ℝ)
    (E : W →ₗ[ℂ] V) (q : Op V) extends Cubic F E q where
  separate : ∀ a b k, ac (active a b) (free k) = 0
  distinct : ∀ a b k, ac (star (active a b)) (free k) = 0
  partners : ∀ a b i j, (a,b) ≠ (i,j) → ac (active i j) (star (active a b)) = 0
  strength : ∀ a b, ac (active a b) (star (active a b)) = (2*(w a b:ℂ)) • 1
  active_odd : ∀ a b, ac totalParity (active a b) = 0
  translate : Op V →ₗ[ℂ] Op V
  translate_mul : ∀ A B, translate (A*B) = translate A * translate B
  invariant : translate q = q
  residual : Op W →ₗ[ℂ] Op W
  unit : residual 1 = 1
  residual_mul : ∀ A B, residual (A*B) = residual A * residual B
  compressed : ∀ A, residual (cut E A) = cut E (translate A)
  phase : J → ℂ
  nontrivial : ∀ b, phase b ≠ 1
  still : ∀ a, residual (F.f (left a)) = F.f (left a)
  moves : ∀ b, residual (F.f (right b)) = phase b • F.f (right b)
  inverse : ∀ a b, translate (star (active a b)) = phase b • star (active a b)

namespace Momentum
variable (h : Momentum F w E q)

def contraction (a : I) (b : J) := cut E (ac q (star (h.active a b)))

theorem even (a : I) (b : J) : br (h.contraction a b) F.parity = 0 := by
  have ht : ac (star (h.active a b)) h.totalParity = 0 := by
    rw [ac_swap,← h.parity_star,← star_ac,h.active_odd,star_zero]
  have ho : ac q h.totalParity = 0 := by rw [ac_swap,h.odd]
  rw [contraction,h.parity.br_cut,br_ac,ht,ho,br_zero,br_zero,add_zero,cut_zero]

theorem comm (a : I) (b : J) (k : Free I J) :
    br (h.contraction a b) (F.f k) = 0 := by
  rw [contraction,(h.lift k).br_cut,br_ac,h.distinct,h.anti,br_zero,br_zero,add_zero,cut_zero]

theorem second (a : I) (b : J) (k l : Free I J) :
    F.second (h.contraction a b) k l =
      cut E (ac (twice q (h.free k) (h.free l)) (star (h.active a b))) := by
  have ht (i) : ac (star (h.active a b)) (star (h.free i)) = 0 := by
    rw [← star_ac,h.separate,star_zero]
  have hd (x y z : Op V) : ac (br x y) z = ac x (br y z) + br (ac x z) y := by
    unfold ac br
    noncomm_ring
  rw [Clifford.second,Clifford.c,Clifford.c,contraction,(h.lift k).dagger.br_cut,
    (h.lift l).dagger.ac_cut,br_ac,ht,br_zero,zero_add,hd,ht,
    show ∀ y : Op V, br 0 y = 0 from fun y => by simp [br],add_zero,ac_swap]
  rfl

theorem charged (a : I) (b : J) :
    h.residual (h.contraction a b) = h.phase b • h.contraction a b := by
  have hc (z : ℂ) (A : Op V) : cut E (z • A) = z • cut E A := by
    ext x
    simp [cut_apply]
  rw [contraction,h.compressed,ac,map_add,h.translate_mul,h.translate_mul,h.invariant,
    h.inverse,smul_mul_assoc,mul_smul_comm,← smul_add,hc]

end Momentum
end FiniteCoupling
