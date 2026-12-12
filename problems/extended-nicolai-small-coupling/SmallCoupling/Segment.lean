import SmallCoupling.Grading
import Fracton.Bridge

/-! Following the perturbation through the CAR splitting equivalences of Fracton.Bridge. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton Fracton.Segment

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def total (S : Segment V n) : End ℂ V := ∑ i, (S.c i).c

theorem trimmed_total {S : Segment V n} {m : Mode V} (h : S.Free m) :
    Intertwines m.split (total S) (liftOdd (total (trim h))) := by
  unfold total
  rw [← liftOdd_sum]
  exact Intertwines.sum _ _ _ (fun i _ => m.split_odd (h.c i).c)

theorem trimmed_zero {S : Segment V n} {m : Mode V} (h : S.Free m) (e : S.q = 0) :
    (trim h).q = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change S.q x = 0
  rw [e,zero_apply]

theorem total_step (S : Segment V (n+1)) :
    total S = total S.prev + S.vertex.c := by
  unfold total
  rw [Fin.sum_univ_castSucc]
  rfl

variable [FiniteDimensional ℂ V]

theorem displayed (S : Segment V n) :
    Intertwines S.display.e (total S) (vertexSum S.display.r n) := by
  induction n generalizing V with
  | zero =>
    have t : total S = (S.c 0).c := by simp [total]
    rw [t]
    exact (S.c 0).split_c
  | succ n ih =>
    let h := S.edge_free
    let k := h.trim S.vertex_free S.last_pair
    let y := Mode.descend S.last_pair
    rw [total_step]
    exact (assemble_left (trimmed_total h) (trimmed_total k) (ih S.shorten)).add
      (assemble_right S.shorten.display.e (S.edge.split_odd S.last_pair.c) y.split_c)

theorem display_zero (S : Segment V n) (e : S.q = 0) : S.display.r = 0 := by
  induction n generalizing V with
  | zero =>
    change (S.c 0).cut S.q (S.cq 0) = 0
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change S.q x = 0
    rw [e,zero_apply]
  | succ n ih =>
    exact ih S.shorten (trimmed_zero _ (trimmed_zero S.edge_free e))

theorem display_positive (S : Segment V n) (e : S.q = 0) (m : Mode V)
    (h : S.Free m) [Nontrivial V] : 1 ≤ finrank ℂ (trim h).display.W := by
  have t : count S.q = 2 * count (trim h).q := m.count_split h.q
  rw [(trim h).display.background,display_zero _ (trimmed_zero h e),e] at t
  have p := Module.finrank_pos (R := ℂ) (M := V)
  simp [count,rk,size] at t
  by_contra! a
  rw [show finrank ℂ (trim h).display.W = 0 by omega] at t
  simp at t
  omega

end SmallCoupling.Graded
