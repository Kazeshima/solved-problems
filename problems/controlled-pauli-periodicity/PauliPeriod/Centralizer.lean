import PauliPeriod.Signs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import PauliPeriod.Projective

/-! A matrix commuting with all binary shifts and all sign characters is scalar. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem separation {x y : V} (h : x ≠ y) : ∃ l : V →ₗ[Bit] Bit, l x ≠ l y := by
  by_contra! e
  apply h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff Bit]
  intro l
  rw [map_sub,e l,sub_self]

variable [Fintype V] [DecidableEq V]

theorem centralizer (A : Matrix V V ℂ)
    (h : ∀ v l, A * (axisU v l).val = (axisU v l).val * A) :
    A = A 0 0 • 1 := by
  ext i j : 1
  by_cases e : i = j
  · subst j
    have d := congrArg (fun M : Matrix V V ℂ => M i 0) (h i 0)
    have t (k : V) : i = k+i ↔ k = 0 := by
      exact ⟨fun g => add_right_cancel (g.symm.trans (zero_add i).symm),
        fun g => by rw [g,zero_add]⟩
    simp [Matrix.mul_apply,axisU_entry,t,twicePhase_zero,mul_ite,ite_mul] at d
    simpa using d
  · obtain ⟨l,g⟩ := separation e
    have d := congrArg (fun M : Matrix V V ℂ => M i j) (h 0 l)
    simp [Matrix.mul_apply,axisU_entry,mul_ite,ite_mul] at d
    have a : A i j = 0 := by
      by_contra u
      rw [mul_comm _ (A i j)] at d
      exact g (twicePhase_inj (phase_inj (mul_left_cancel₀ u d.symm)))
    simp [a,Matrix.one_apply,e]

theorem proportional_from_conjugates {A A' B B' : Matrix V V ℂ}
    (a : A'*A = 1) (b : B'*B = 1)
    (e : ∀ v l, A * (axisU v l).val * A' = B * (axisU v l).val * B') :
    Proportional A B := by
  have t : ∀ v l, B'*A*(axisU v l).val = (axisU v l).val*(B'*A) := by
    intro v l
    have g := congrArg (fun M => B'*M*A) (e v l)
    simp only [← mul_assoc,b,one_mul] at g
    rw [mul_assoc _ A',a,mul_one,mul_assoc _ B'] at g
    exact g
  have q := centralizer _ t
  let z := (B'*A) 0 0
  have f : A = z • B := by
    have u := congrArg (fun M => B*M) q
    dsimp only at u
    rw [← mul_assoc,Matrix.mul_eq_one_comm.mp b,one_mul,Matrix.mul_smul,mul_one] at u
    exact u
  refine ⟨z,fun h => ?_,f⟩
  rw [f,h,zero_smul,mul_zero] at a
  exact zero_ne_one a

end
end PauliPeriod
