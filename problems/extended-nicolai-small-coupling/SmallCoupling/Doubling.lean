import SmallCoupling.Modes
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Doubling a finite Hilbert space to add a CAR mode. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


namespace Fock

open ContinuousLinearMap

variable [FiniteDimensional ℂ V]

abbrev Two (V : Type) := WithLp 2 (V × V)

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
private theorem eq_pair {x y : Two V} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  (WithLp.linearEquiv 2 ℂ (V × V)).injective (Prod.ext h k)

private def make (f : Module.End ℂ (V × V)) : Op (Two V) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ (V × V)).symm.conj f)

def front : Op (Two V) :=
  make ((LinearMap.inl ℂ V V).comp (LinearMap.snd ℂ V V))

private def back : Op (Two V) :=
  make ((LinearMap.inr ℂ V V).comp (LinearMap.fst ℂ V V))

def lift (a : Op V) : Op (Two V) :=
  make (a.toLinearMap.prodMap (-a.toLinearMap))

section Identities

omit [CompleteSpace V] in
@[simp] private theorem front_fst (x : Two V) : (front x).fst = x.snd := rfl
omit [CompleteSpace V] in
@[simp] private theorem front_snd (x : Two V) : (front x).snd = 0 := rfl
omit [CompleteSpace V] in
@[simp] private theorem back_fst (x : Two V) : (back x).fst = 0 := rfl
omit [CompleteSpace V] in
@[simp] private theorem back_snd (x : Two V) : (back x).snd = x.fst := rfl
omit [CompleteSpace V] in
@[simp] private theorem lift_fst (a : Op V) (x : Two V) : (lift a x).fst = a x.fst := rfl
omit [CompleteSpace V] in
@[simp] private theorem lift_snd (a : Op V) (x : Two V) : (lift a x).snd = -a x.snd := rfl

private theorem star_front : star (front (V := V)) = back := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [star_eq_adjoint,adjoint_inner_right]
  simp

omit [CompleteSpace V] in
theorem front_nil : ac (front (V := V)) front = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac]

theorem front_car : ac (front (V := V)) (star front) = 1 := by
  rw [star_front]
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac]

omit [CompleteSpace V] in
theorem front_lift (a : Op V) : ac front (lift a) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac]

theorem lift_star_front (a : Op V) : ac (lift a) (star front) = 0 := by
  rw [star_front]
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac]

omit [CompleteSpace V] in
theorem lift_ac {a b : Op V} (h : ac a b = 0) : ac (lift a) (lift b) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac,ac_apply h]

end Identities

theorem star_lift (a : Op V) : star (lift a) = lift (star a) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [star_eq_adjoint,adjoint_inner_right,star_eq_adjoint]
  simp [adjoint_inner_right]

theorem lift_car {a : Op V} (h : ac a (star a) = 1) :
    ac (lift a) (star (lift a)) = 1 := by
  rw [star_lift]
  apply ContinuousLinearMap.ext
  intro v
  apply eq_pair <;> simp [ac,ac_one h]

end Fock
end SmallCoupling
