import FiniteCoupling.Dominance
import Mathlib.Tactic.Positivity

/-! Continuum tests for the competing sectors in the strip proof. -/

noncomputable section
namespace FiniteCoupling.Certificate

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [Module ℝ V] [FiniteDimensional ℝ V] in
theorem segment {L R : V → ℝ} (hl : Pos L) (hr : Pos R)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Pos (fun x => (1-t)*L x + t*R x) := by
  intro x hx
  change 0 < (1-t)*L x + t*R x
  rcases ht.eq_or_lt with he|he
  · rw [← he]
    simpa using hl x hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (hl x hx).le)
      (mul_pos he (hr x hx))

theorem quartic {a b c d e g : ℝ} (hg : 0 < g) (ht : 6*g ≤ 1)
    (h₀ : 0 < 15552*a)
    (h₁ : 0 < 15552*a + 648*b)
    (h₂ : 0 < 15552*a + 1296*b + 72*c)
    (h₃ : 0 < 15552*a + 1944*b + 216*c + 18*d)
    (h₄ : 0 < 15552*a + 2592*b + 432*c + 72*d + 12*e) :
    0 < a + b*g + c*g^2 + d*g^3 + e*g^4 := by
  have hh : 0 ≤ 1-6*g := sub_nonneg.mpr ht
  have h := add_pos_of_nonneg_of_pos (add_nonneg
      (add_nonneg (add_nonneg
        (mul_nonneg (show 0 ≤ (1-6*g)^4 by positivity) h₀.le)
        (mul_nonneg (show 0 ≤ 4*(6*g)*(1-6*g)^3 by positivity) h₁.le))
        (mul_nonneg (show 0 ≤ 6*(6*g)^2*(1-6*g)^2 by positivity) h₂.le))
        (mul_nonneg (show 0 ≤ 4*(6*g)^3*(1-6*g) by positivity) h₃.le))
      (mul_pos (show 0 < (6*g)^4 by positivity) h₄)
  ring_nf at h
  linarith only [h]

/-- An arbitrary Laurent change at the specified coupling is allowed.
Once the polynomial identity and the five tests hold, nonsingularity of
the change of basis is a consequence. -/
theorem bernstein {A : V → ℝ} (hA : A 0 = 0) (X : V →ₗ[ℝ] V)
    (a b c d e : V → ℝ) {g : ℝ} (hg : 0 < g) (ht : 6*g ≤ 1)
    (hp : ∀ x, A (X x) = a x + b x*g + c x*g^2 + d x*g^3 + e x*g^4)
    (h₀ : Pos (fun x => 15552*a x))
    (h₁ : Pos (fun x => 15552*a x + 648*b x))
    (h₂ : Pos (fun x => 15552*a x + 1296*b x + 72*c x))
    (h₃ : Pos (fun x => 15552*a x + 1944*b x + 216*c x + 18*d x))
    (h₄ : Pos (fun x => 15552*a x + 2592*b x + 432*c x + 72*d x + 12*e x)) :
    Pos A := by
  apply congruence hA X
  intro x hx
  change 0 < A (X x)
  rw [hp]
  exact quartic hg ht (h₀ x hx) (h₁ x hx) (h₂ x hx) (h₃ x hx) (h₄ x hx)

end FiniteCoupling.Certificate
