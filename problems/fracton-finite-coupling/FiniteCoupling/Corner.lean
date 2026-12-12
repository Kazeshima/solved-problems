import FiniteCoupling.Algebra

/-! Compression to a subspace and differentiation of a cubic supercharge.
The embedding intertwines the residual creation and annihilation operators. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V W I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

def cut (E : W →ₗ[ℂ] V) (T : Op V) : Op W := adjoint E ∘ₗ T ∘ₗ E

theorem cut_apply (E : W →ₗ[ℂ] V) (T : Op V) (x : W) :
    cut E T x = adjoint E (T (E x)) := rfl

theorem cut_star (E : W →ₗ[ℂ] V) (T : Op V) :
    star (cut E T) = cut E (star T) := by
  simp only [cut,star_eq_adjoint,adjoint_comp,adjoint_adjoint]
  rfl

theorem cut_neg (E : W →ₗ[ℂ] V) (T : Op V) : cut E (-T) = -cut E T := by
  ext x
  simp [cut_apply]

theorem cut_zero (E : W →ₗ[ℂ] V) : cut E 0 = 0 := by
  ext x
  simp [cut_apply]

theorem cut_form (E : W →ₗ[ℂ] V) (T : Op V) (x : W) :
    form (cut E T) x = form T (E x) := by
  rw [form,cut_apply,adjoint_inner_left,form]

structure Lift (E : W →ₗ[ℂ] V) (a : Op W) (A : Op V) : Prop where
  right : ∀ x, A (E x) = E (a x)
  left : ∀ x, adjoint E (A x) = a (adjoint E x)

namespace Lift
variable {E : W →ₗ[ℂ] V} {a : Op W} {A : Op V} (h : Lift E a A)
include h

theorem dagger : Lift E (star a) (star A) := by
  rw [star_eq_adjoint,star_eq_adjoint]
  constructor
  · intro x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left,← adjoint_inner_right E,← adjoint_inner_right E,
      h.left,adjoint_inner_left]
  · intro x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left,adjoint_inner_left,adjoint_inner_left,h.right,
      adjoint_inner_left]

theorem ac_cut (T : Op V) : ac (cut E T) a = cut E (ac T A) := by
  ext x
  simp only [ac,add_apply,End.mul_apply,cut_apply,h.right,map_add,h.left]

theorem br_cut (T : Op V) : br (cut E T) a = cut E (br T A) := by
  ext x
  simp only [br,sub_apply,End.mul_apply,cut_apply,h.right,map_sub,h.left]

end Lift

/-- Two creation derivatives of the Hamiltonian contract the adjoint
supercharge with a single annihilator. -/
theorem derivative_ham (q x y : Op V) (hx : ac q x = 0) (hy : ac q y = 0) :
    ac (br (ham q) (star x)) (star y) =
      ac (star q) (br (ac q (star x)) (star y)) := by
  have hx' : ac (star q) (star x) = 0 := by rw [← star_ac,hx,star_zero]
  have hy' : ac (star q) (star y) = 0 := by rw [← star_ac,hy,star_zero]
  change ac (br (ac (star q) q) (star x)) (star y) = _
  rw [br_ac,hx',br_zero,add_zero]
  have h (a b c : Op V) : ac (br a b) c = ac a (br b c) + br (ac a c) b := by
    unfold ac br
    noncomm_ring
  rw [h,hy']
  simp [br]

end FiniteCoupling
