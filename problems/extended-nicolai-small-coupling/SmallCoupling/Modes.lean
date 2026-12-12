import SmallCoupling.Sector

/-! Intertwiners of finite CAR families, with range in any nonzero invariant subspace. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W]

open ContinuousLinearMap
open scoped InnerProductSpace

/-- Two realizations of one generator are intertwined on the nose. -/
def Carries (A : V →ₗ[ℂ] W) (a : Op V) (b : Op W) : Prop :=
  ∀ v, A (a v) = b (A v)

/-- Install intertwining for one additional generator and its adjoint. -/
def install (r : Op V) (s : Op W) (A : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  (s * star s).toLinearMap.comp (A.comp (r * star r).toLinearMap) +
    (star s).toLinearMap.comp (A.comp r.toLinearMap)

theorem installed (r : Op V) (s : Op W) (A : V →ₗ[ℂ] W) (v : V) :
    install r s A v = s (star s (A (r (star r v)))) + star s (A (r v)) := rfl

section One
variable {r : Op V} {s : Op W} (A : V →ₗ[ℂ] W)
  (rr : ac r r = 0) (ss : ac s s = 0) (rd : ac r (star r) = 1) (sd : ac s (star s) = 1)

include rr ss rd in
theorem install_left : Carries (install r s A) r s := by
  intro v
  have t := ac_one rd (r v)
  rw [nil_apply rr, map_zero, add_zero] at t
  rw [installed, installed, t, nil_apply rr, map_zero, map_zero, add_zero,
    map_add, nil_apply ss, zero_add]

include rr ss sd in
theorem install_right : Carries (install r s A) (star r) (star s) := by
  intro v
  have t := ac_one sd (star s (A (r (star r v))))
  rw [nil_apply (ac_star_zero ss), map_zero, zero_add] at t
  rw [installed, installed, nil_apply (ac_star_zero rr), map_zero, map_zero, map_zero,
    map_zero, zero_add, map_add, t, nil_apply (ac_star_zero ss), add_zero]

include rd sd in
theorem install_vacuum {u : V} (hu : r u = 0) (hw : s (A u) = 0) :
    install r s A u = A u := by
  have a := ac_one rd u
  have b := ac_one sd (A u)
  rw [hu, map_zero, add_zero] at a
  rw [hw, map_zero, add_zero] at b
  rw [installed, a, b, hu, map_zero, map_zero, add_zero]

theorem install_keep {a : Op V} {b : Op W} (h : Carries A a b)
    (e : ac r a = 0) (d : ac (star r) a = 0)
    (f : ac s b = 0) (k : ac (star s) b = 0) :
    Carries (install r s A) a b := by
  intro v
  rw [installed, installed, ac_apply d, map_neg, ac_apply e, neg_neg, h,
    ac_apply k, map_neg, ac_apply f, neg_neg, ac_apply e, map_neg, h, map_neg,
    ac_apply k, neg_neg, map_add]

end One

structure Modes (ι : Type) [DecidableEq ι] (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] where
  m : ι → Op V
  mm : ∀ i j, ac (m i) (m j) = 0
  md : ∀ i j, ac (m i) (star (m j)) = if i = j then 1 else 0

namespace Modes

variable {ι : Type} [DecidableEq ι] (R : Modes ι V) (S : Modes ι W)

theorem same (i : ι) : ac (R.m i) (star (R.m i)) = 1 := by rw [R.md, if_pos rfl]

theorem diff {i j : ι} (h : i ≠ j) : ac (R.m i) (star (R.m j)) = 0 :=
  (R.md _ _).trans (if_neg h)

/-- The vacuum can be reached from any nonzero source by a word of annihilators. -/
theorem reachable {v : V} (hv : v ≠ 0) (t : Finset ι) :
    ∃ u, u ≠ 0 ∧ (∀ i ∈ t, R.m i u = 0) ∧
      ∀ p : V → Prop, (∀ i w, p w → p (R.m i w)) → p v → p u := by
  induction t using Finset.induction_on with
  | empty => exact ⟨v,hv,by simp,fun _ _ h => h⟩
  | @insert i t hi ih =>
    obtain ⟨u,hu,h,w⟩ := ih
    by_cases hz : R.m i u = 0
    · exact ⟨u,hu,by simpa using And.intro hz h,w⟩
    refine ⟨R.m i u,hz,?_,fun p a b => a i _ (w p a b)⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact nil_apply (R.mm _ _) _
    rw [ac_apply (R.mm _ _), h j hj, map_zero, neg_zero]

end Modes
end SmallCoupling
