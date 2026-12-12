import FiniteCoupling.Dominance

/-! Rounding entries down and subtracting the dimension times the identity
gives a strict lower form. This treats dyadic scaling as an arbitrary
square linear map with an exact relation checked on the quadratic forms. -/

noncomputable section
namespace FiniteCoupling.Certificate
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def error (e : ι → ι → ℝ) (i j : ι) :=
  (if j = i then (Fintype.card ι : ℝ) else 0) + e i j

theorem error_pos {e : ι → ι → ℝ} (hs : ∀ i j, e i j = e j i)
    (h : ∀ i j, 0 ≤ e i j ∧ e i j < 1) : Pos (quad (error e)) := by
  apply Check.pos
  constructor
  · intro i j
    simp only [error,hs i j,eq_comm]
  intro i
  have hn (j : ι) : 0 ≤ error e i j := by
    exact add_nonneg (by split <;> positivity) (h i j).1
  have ht : (∑ j, e i j) < ∑ _ : ι, (1:ℝ) :=
    sum_lt_sum_of_nonempty ⟨i,mem_univ i⟩ (fun j _ => (h i j).2)
  simp at ht
  have he (j) : |error e i j| = error e i j := abs_of_nonneg (hn j)
  simp only [he]
  simp only [error,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  linarith [(h i i).1]

theorem rounded {A B Z e : ι → ι → ℝ} (D P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hs : ∀ i j, e i j = e j i) (h : ∀ i j, 0 ≤ e i j ∧ e i j < 1)
    (lower : ∀ x, quad A (D x) = quad B x + quad (error e) x)
    (change : ∀ x, quad B (P x) = quad Z x)
    (certificate : Check Z) : Pos (quad A) := by
  have hb : Pos (quad B) := by
    apply congruence (by simp [quad]) P
    intro x hx
    change 0 < quad B (P x)
    rw [change]
    exact certificate.pos x hx
  apply congruence (by simp [quad]) D
  intro x hx
  change 0 < quad A (D x)
  rw [lower]
  exact add_pos (hb _ hx) (error_pos hs h _ hx)

end FiniteCoupling.Certificate
