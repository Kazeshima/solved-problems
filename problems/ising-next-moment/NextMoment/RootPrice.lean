import NextMoment.RootCost

/-! The alternative when all spanning obstructions have a leaf at the root. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

theorem leaf_cost (h : G.Failed U D) (hm : G.Minimum U) (hn : ¬ G.Cyclic U D)
    (b : V → ℝ) (hb : ∀ v ∈ U, 0 ≤ b v ∧ b v ≤ 1) :
    G.cost b U D ≤
      4 * (U.card + 1 : ℝ) - 4 * (∑ v ∈ U, (1-b v)) + 2 * G.otherExcess b U D := by
  let c (v) : ℝ := if v = G.a then 0 else b v
  have hc : ∀ v ∈ U, 0 ≤ c v ∧ c v ≤ 1 := by
    intro v hv
    by_cases he : v = G.a
    · simp [c,he]
    simpa [c,he] using hb v hv
  have val (v) (hv : v ∈ U.erase G.a) : c v = b v := if_neg (mem_erase.mp hv).1
  have root : c G.a = 0 := if_pos rfl
  have ex : G.excess c U D = G.otherExcess b U D := by
    rw [excess,← sum_erase_add _ _ h.root,root,zero_mul,add_zero,otherExcess]
    exact sum_congr rfl fun v hv => by rw [val v hv]
  have z : (∑ v ∈ U, (1-c v)) = (∑ v ∈ U, (1-b v)) + b G.a := by
    rw [← sum_erase_add _ _ h.root,← sum_erase_add U (fun v => 1-b v) h.root,root]
    rw [sum_congr rfl (g := fun v => 1-b v) (fun v hv => by rw [val v hv])]
    ring
  have cp : G.cost b U D = G.cost c U D + b G.a * (2 * (G.options D G.a).card) := by
    unfold cost
    rw [← sum_erase_add _ _ h.root,← sum_erase_add U (fun v =>
      c v * ((G.factor v : ℝ) * (G.options D v).card)) h.root,root,zero_mul,add_zero]
    congr 1
    · exact sum_congr rfl fun v hv => by rw [val v hv]
    · simp [factor]
  have le := split_bound h hm c hc
  rw [ex,z] at le
  have ls : ((G.options D G.a).card : ℝ) ≤ 2 := by exact_mod_cast acyclic_root h hm hn
  linarith only [cp,le,mul_le_mul_of_nonneg_left ls (hb _ h.root).1]


end Cover
end
end NextMoment
