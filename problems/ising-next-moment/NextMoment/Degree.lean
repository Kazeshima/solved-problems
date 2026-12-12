import NextMoment.Multiplicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The degrees of a smallest witness, with one extra root incidence. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

theorem Failed.two (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U) (ha : u ≠ G.a) :
    2 ≤ (G.star D u).card := by
  by_contra hn
  have pos := card_pos.mpr (h.touched hu)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (G.star D u).card = 1 by omega)
  have he : i ∈ D ∧ G.Touch u i := mem_star.mp (by rw [hi]; simp)
  have fresh (j : E) (hj : j ∈ D.erase i) : G.l j ≠ u ∧ G.r j ≠ u := by
    have hh : ¬ G.Touch u j := by
      intro ht
      have hh := mem_star.mpr (show j ∈ D ∧ G.Touch u j from ⟨(mem_erase.mp hj).2,ht⟩)
      rw [hi,mem_singleton] at hh
      exact (mem_erase.mp hj).1 hh
    exact not_or.mp hh
  have inside : G.On (U.erase u) (D.erase i) := by
    intro j hj
    have ho := h.edges j (mem_erase.mp hj).2
    exact ⟨mem_erase.mpr ⟨(fresh j hj).1,ho.1⟩,mem_erase.mpr ⟨(fresh j hj).2,ho.2⟩⟩
  have connected : G.Conn (U.erase u) (D.erase i) := by
    intro p hp v hv
    let w := if G.l i = u then G.r i else G.l i
    let q (y : V) := if y = u then p w else p y
    have heq : ∀ j ∈ D, q (G.l j) ↔ q (G.r j) := by
      intro j hj
      by_cases hj' : j = i
      · subst j
        rcases he.2 with hl|hr
        · simp [q,w,hl,(G.loopless i).symm.trans_eq hl]
        · simp [q,w,hr,(G.loopless i).trans_eq hr]
      · have hb := mem_erase.mpr (show j ≠ i ∧ j ∈ D from ⟨hj',hj⟩)
        simpa [q,(fresh j hb).1,(fresh j hb).2] using hp _ hb
    simpa [q,ha.symm,(mem_erase.mp hv).1] using h.conn q heq v (mem_erase.mp hv).2
  have root := mem_erase.mpr (show G.a ≠ u ∧ G.a ∈ U from ⟨ha.symm,h.root⟩)
  obtain ⟨f,hf⟩ := hm.solve (card_erase_lt_of_mem hu) root inside connected
  obtain ⟨g,hg⟩ := hf.attach inside root (not_mem_erase u U) he.2
  rw [insert_erase he.1] at hg
  exact h.clash g hg

def adjusted (G : Cover V E I) (D : Finset E) (u : V) :=
  (G.star D u).card + if u = G.a then 1 else 0

theorem adjusted_min (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U) :
    2 ≤ G.adjusted D u := by
  unfold adjusted
  split
  · have := card_pos.mpr (h.touched hu)
    omega
  next hne => exact h.two hm hu hne

theorem degree_sum (ho : G.On U D) :
    ∑ u ∈ U, (G.star D u).card = 2 * D.card := by
  have val (u : V) :
      (G.star D u).card =
      ∑ i ∈ D, ((if G.l i = u then 1 else 0) + if G.r i = u then 1 else 0) := by
    have he := sum_boole (α := ℕ) (G.Touch u) D
    rw [Nat.cast_id] at he
    unfold star
    rw [← he]
    apply sum_congr rfl
    intro i _
    by_cases h : G.l i = u
    · simp [Touch,h,(G.loopless i).symm.trans_eq h]
    · simp [Touch,h]
  simp_rw [val]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ D, 2 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos (ho i hi).1,if_pos (ho i hi).2]
    _ = _ := by simp [Nat.mul_comm]

theorem adjusted_sum (h : G.Failed U D) :
    ∑ u ∈ U, G.adjusted D u = 2 * D.card + 1 := by
  unfold adjusted
  rw [sum_add_distrib,degree_sum h.edges,sum_ite_eq',if_pos h.root]

theorem adjusted_max (h : G.Failed U L) (hm : G.Minimum U) (hu : u ∈ U)
    (hc : L.card = U.card) : G.adjusted L u ≤ 3 := by
  have hpart := sum_le_sum (s := U.erase u) (f := fun _ => 2)
    (g := G.adjusted L) (fun _ hw => adjusted_min h hm (mem_erase.mp hw).2)
  rw [sum_const,smul_eq_mul] at hpart
  have he := sum_erase_add U (G.adjusted L) hu
  rw [adjusted_sum h,hc] at he
  have := card_erase_add_one hu
  omega

theorem weighted_options_le (G : Cover V E I) (D : Finset E) (u : V) :
    G.factor u * (G.options D u).card ≤ 2 ^ G.adjusted D u := by
  classical
  have hi : (G.options D u).card ≤ 2 ^ (G.star D u).card := by
    rw [← card_powerset]
    exact card_filter_le ..
  apply (Nat.mul_le_mul_left _ hi).trans
  unfold factor adjusted
  split <;> simp [pow_succ,Nat.mul_comm]

end Cover
end
end NextMoment
