import FiniteCoupling.Interaction

/-! Reconstruction from the double creation derivatives. -/

noncomputable section
namespace FiniteCoupling.Clifford
open Module LinearMap

variable {V I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (F : Clifford V (Free I J)) (w : I → J → ℝ)

structure Derivatives (T : Op V) : Prop where
  self : star T = T
  even : br T F.parity = 0
  invariant : F.flip T = T
  uniform : ∀ k, F.second T none k = 0
  first : ∀ a b, F.second T (left a) (left b) = 0
  other : ∀ a b, F.second T (right a) (right b) = 0
  both : ∀ a b, F.second T (left a) (right b) =
    (2*(w a b:ℂ)) • (F.c (left a) * F.c (right b))

variable [Fintype I] [Fintype J] {F w} {T : Op V}

theorem Derivatives.matching (h : F.Derivatives w T) (k l : Free I J) :
    F.second T k l = F.second (F.interaction w) k l := by
  rcases k with _|(a|b) <;> rcases l with _|(u|v)
  · rw [h.uniform,F.interaction_none]
  · rw [h.uniform,F.interaction_none]
  · rw [h.uniform,F.interaction_none]
  · rw [F.second_swap T,F.second_swap (F.interaction w),h.uniform,F.interaction_none]
  · exact (h.first a u).trans (F.interaction_same_left w a u).symm
  · exact (h.both a v).trans (F.interaction_edge w a v).symm
  · rw [F.second_swap T,F.second_swap (F.interaction w),h.uniform,F.interaction_none]
  · rw [F.second_swap T,F.second_swap (F.interaction w)]
    exact congrArg Neg.neg ((h.both u b).trans (F.interaction_edge w u b).symm)
  · exact (h.other b v).trans (F.interaction_same_right w b v).symm

theorem Derivatives.extract (h : F.Derivatives w T) :
    ∃ t : ℝ, T = (t:ℂ) • (1 : Op V) + F.interaction w := by
  have hr : F.Rigid (T - F.interaction w) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [star_sub,h.self,F.interaction_self]
    · have h₁ := (br_zero_iff _ _).mp h.even
      have h₂ := (br_zero_iff _ _).mp (F.interaction_even w)
      rw [br_zero_iff,sub_mul,mul_sub,h₁,h₂]
    · rw [map_sub,h.invariant,F.interaction_flip]
    · intro k l
      change F.secondMap k l (T - F.interaction w) = 0
      rw [map_sub,sub_eq_zero]
      exact h.matching k l
  obtain ⟨t,ht⟩ := F.rigid_scalar hr
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

end FiniteCoupling.Clifford
