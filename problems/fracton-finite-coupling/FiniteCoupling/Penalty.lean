import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! A weighted bipartite graph on residual modes. If right-hand bits
disagree, the shared weights of those columns force a positive cost.
Otherwise a single incorrect left-hand bit pays its full row sum. -/

noncomputable section
namespace FiniteCoupling
open Finset

abbrev Pattern (I J : Type) := Bool × (I → Bool) × (J → Bool)

/-- Coordinates are the uniform c bit and the common right-hand bit. -/
def polarized {I J : Type} (b : Bool × Bool) : Pattern I J :=
  (b.1,fun _ => !b.2,fun _ => b.2)

variable {I J : Type} [Fintype I] [Fintype J]

structure Cut (w : I → J → ℝ) (δ : ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ w i j
  rows : ∀ i, δ ≤ ∑ j, w i j
  overlap : ∀ p q, p ≠ q → δ ≤ ∑ i, min (w i p) (w i q)

def cost (w : I → J → ℝ) (x : Pattern I J) :=
  ∑ i, ∑ j, if x.2.1 i = x.2.2 j then w i j else 0

theorem cost_polarized (w : I → J → ℝ) (b : Bool × Bool) :
    cost w (polarized b) = 0 := by
  rcases b with ⟨a,_|_⟩ <;> simp [cost,polarized]

variable {w : I → J → ℝ} {δ : ℝ} (h : Cut w δ)
include h

theorem Cut.gap [Nonempty J] (x : Pattern I J) :
    (∃ b, x = polarized b) ∨ δ ≤ cost w x := by
  let c (i : I) (j : J) : ℝ := if x.2.1 i = x.2.2 j then w i j else 0
  have hn (i j) : 0 ≤ c i j := by
    unfold c
    split
    · exact h.nonnegative i j
    · exact le_rfl
  obtain ⟨p⟩ := ‹Nonempty J›
  by_cases same : ∀ q, x.2.2 q = x.2.2 p
  · by_cases mismatch : ∃ i, x.2.1 i = x.2.2 p
    · obtain ⟨i,hi⟩ := mismatch
      right
      have hc : ∑ j, c i j = ∑ j, w i j := by
        exact sum_congr rfl fun j _ => if_pos (hi.trans (same j).symm)
      calc
        δ ≤ ∑ j, w i j := h.rows i
        _ = ∑ j, c i j := hc.symm
        _ ≤ cost w x := single_le_sum (f := fun i => ∑ j, c i j)
          (fun k _ => sum_nonneg (fun j _ => hn k j)) (mem_univ i)
    · left
      refine ⟨(x.1,x.2.2 p),Prod.ext rfl (Prod.ext (funext ?_) (funext same))⟩
      intro i
      have ne : x.2.1 i ≠ x.2.2 p := fun e => mismatch ⟨i,e⟩
      change x.2.1 i = !(x.2.2 p)
      cases ha : x.2.1 i <;> cases hb : x.2.2 p <;> simp_all only [Bool.not_true,
        Bool.not_false,ne_eq,not_true_eq_false,not_false_eq_true]
  · right
    obtain ⟨q,hq⟩ := not_forall.mp same
    have hd : p ≠ q := fun hp => hq (congrArg x.2.2 hp.symm)
    refine (h.overlap p q hd).trans (sum_le_sum ?_)
    intro i _
    have step {j} (hj : x.2.1 i = x.2.2 j) : w i j ≤ ∑ r, c i r := by
      have he : c i j = w i j := if_pos hj
      rw [← he]
      exact single_le_sum (f := c i) (fun r _ => hn i r) (mem_univ j)
    by_cases hp : x.2.1 i = x.2.2 p
    · exact (min_le_left _ _).trans (step hp)
    · have eq : x.2.1 i = x.2.2 q := by
        cases ha : x.2.1 i <;> cases hb : x.2.2 q <;> cases hc : x.2.2 p <;>
          simp_all only [ne_eq,not_true_eq_false,not_false_eq_true]
      exact (min_le_right _ _).trans (step eq)

end FiniteCoupling
