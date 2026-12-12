import NextMoment.Cyclic

/-! Separate the two types of rooted obstructions and assign the edge costs. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A : Finset E}

def InClass (G : Cover V E I) (U : Finset V) (D : Finset E) (t : Bool) :=
  if t then G.Cyclic U D else ¬ G.Cyclic U D

open scoped Classical in
def group (G : Cover V E I) (A : Finset E) (U : Finset V) (t : Bool) :=
  (G.family A U).filter fun D => G.InClass U D t

theorem mem_group {t : Bool} :
    D ∈ G.group A U t ↔ D ⊆ A ∧ G.Failed U D ∧ G.InClass U D t := by
  classical
  simp [group,mem_family,and_assoc]

def charge (G : Cover V E I) (U : Finset V) (D : Finset E) (t : Bool) :=
  if t then G.cycEdges U D else G.removable U D

def available (G : Cover V E I) (A : Finset E) (t : Bool) :=
  if t then G.star A G.a else A

def rate (G : Cover V E I) (b : V → ℝ) (v : V) (t : Bool) :=
  if t then b G.a else b v

def scale (t : Bool) : ℝ := if t then 2 else 1

variable {t : Bool}

theorem charge_sub (t : Bool) : G.charge U D t ⊆ D := by
  cases t
  · exact fun _ h => (mem_removable.mp h).1
  · exact fun _ h => (mem_star.mp (mem_cycEdges.mp h).1).1

theorem charge_available (t : Bool) (hs : D ⊆ A) :
    G.charge U D t ⊆ G.available A t := by
  cases t
  · exact (charge_sub false).trans hs
  · exact fun _ h => star_mono hs (mem_cycEdges.mp h).1

theorem charge_delete (h : D ∈ G.group A U t) (he : e ∈ G.charge U D t) :
    D.erase e ∈ G.group A U t := by
  obtain ⟨hs,hd,ht⟩ := mem_group.mp h
  apply mem_group.mpr
  refine ⟨(erase_subset ..).trans hs,?_⟩
  cases t
  · exact ⟨(mem_removable.mp he).2,fun hc : G.Cyclic U (D.erase e) =>
      (show ¬ G.Cyclic U D from ht) (hc.mono (erase_subset ..))⟩
  · have hc := (mem_cycEdges.mp he).2
    obtain ⟨K,hk,hl,_⟩ := hc
    exact ⟨hl.enlarge hk (hd.edges.mono (erase_subset ..)),(mem_cycEdges.mp he).2⟩

theorem charge_edges (h : G.Failed U D) :
    ∑ v ∈ U.erase G.a, (G.star (G.cycEdges U D) v).card = (G.cycEdges U D).card := by
  have he : G.star (G.cycEdges U D) G.a = G.cycEdges U D := by
    exact Subset.antisymm star_sub
      (fun i hi => mem_star.mpr ⟨hi,(mem_star.mp (mem_cycEdges.mp hi).1).2⟩)
  have hc : G.cycEdges U D ⊆ D := charge_sub true
  have e := degree_sum (h.edges.mono hc)
  rw [← sum_erase_add _ _ h.root,he] at e
  omega

def relief (G : Cover V E I) (b : V → ℝ) (U : Finset V) (D : Finset E) (t : Bool) :=
  ∑ v ∈ U.erase G.a, G.rate b v t * (G.star (G.charge U D t) v).card

theorem group_cost (h : G.Failed U D) (hm : G.Minimum U) (hc : G.InClass U D t)
    (b : V → ℝ) (hb : ∀ v ∈ U, 0 ≤ b v ∧ b v ≤ 1) :
    G.cost b U D ≤
      4 * (U.card + 1 : ℝ) - 4 * (scale t * (1-b G.a) +
        ∑ v ∈ U.erase G.a, (1-b v)) + 2 * G.relief b U D t := by
  cases t
  · have hh := leaf_cost h hm hc b hb
    rw [← sum_erase_add U (fun v => 1-b v) h.root,add_comm (∑ v ∈ U.erase G.a, (1-b v))] at hh
    simpa [scale,relief,rate,charge,otherExcess] using hh
  · have hh := Cyclic.price hc hm h b (fun v hv => (hb v hv).1)
    have hsum : G.relief b U D true = b G.a * (G.cycEdges U D).card := by
      simp only [relief,rate,charge,if_true,← mul_sum,← Nat.cast_sum,charge_edges h]
    rw [hsum,scale,if_pos rfl]
    have eq := sum_erase_add U (fun v => 1 - b v) h.root
    rw [sum_sub_distrib (s := U),sum_const,nsmul_eq_mul] at eq
    dsimp only at eq
    linarith only [eq,hh]

end Cover
end
end NextMoment
