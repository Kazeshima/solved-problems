import NextMoment.Cost
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The edge parameters use b = exp(-2J). -/

namespace NextMoment
noncomputable section

structure Parameters (E : Type*) where
  b : E → ℝ
  pos : ∀ i, 0 < b i
  lt : ∀ i, b i < 1

namespace Parameters
open Finset
variable {E : Type*} (P : Parameters E)

def tau (i : E) := (1-P.b i^2) / P.b i^2
def prob (i : E) := 1-P.b i^2

theorem prob_pos (i : E) : 0 < P.prob i := by
  unfold prob
  nlinarith [P.pos i,P.lt i]

theorem tau_pos (i : E) : 0 < P.tau i := div_pos (P.prob_pos i) (pow_pos (P.pos i) 2)

theorem odds (i : E) : P.tau i * (1-P.prob i) = P.prob i := by
  have hn := (P.pos i).ne'
  unfold tau prob
  field_simp

theorem prob_lt (i : E) : P.prob i < 1 := sub_lt_self _ (pow_pos (P.pos i) 2)

theorem mass_pos (L : Finset E) : 0 < ∏ i ∈ L, P.b i := prod_pos fun i _ => P.pos i

theorem mass_le (L : Finset E) : (∏ i ∈ L, P.b i) ≤ 1 :=
  prod_le_one (fun i _ => (P.pos i).le) (fun i _ => (P.lt i).le)

def drift (L : Finset E) :=
  2 * (1 - ∏ i ∈ L, P.b i) - (∏ i ∈ L, P.b i) * ∑ i ∈ L, P.prob i

theorem drift_pos {L : Finset E} (h : L.Nonempty) : 0 < P.drift L := by
  classical
  induction L using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty h)
  | @insert i T hi ih =>
    have prev : 0 ≤ P.drift T := by
      by_cases he : T.Nonempty
      · exact (ih he).le
      · simp [not_nonempty_iff_eq_empty.mp he,drift]
    have big := mul_nonneg (P.pos i).le prev
    have mid := mul_le_mul_of_nonneg_left (P.mass_le T) (mul_pos (P.pos i) (P.prob_pos i)).le
    have room := mul_pos (pow_pos (sub_pos.mpr (P.lt i)) 2) (add_pos (P.pos i) (by norm_num : (0:ℝ) < 2))
    unfold drift at big ⊢
    rw [prod_insert hi,sum_insert hi]
    unfold prob at mid big ⊢
    linarith

end Parameters
end
end NextMoment
