import NextMoment.Root

/-! A correction charged only to witnesses that retain a cycle at the root. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

def cycEdges (G : Cover V E I) (U : Finset V) (D : Finset E) : Finset E := by
  classical
  exact (G.star D G.a).filter (fun i => G.Cyclic U (D.erase i))

theorem mem_cycEdges : e ∈ G.cycEdges U D ↔ e ∈ G.star D G.a ∧ G.Cyclic U (D.erase e) := by
  classical
  exact mem_filter

theorem Cyclic.mono (h : G.Cyclic U L) (hs : L ⊆ D) : G.Cyclic U D := by
  obtain ⟨K,hk,hl⟩ := h
  exact ⟨K,hk.trans hs,hl⟩

theorem root_extras (h : G.Failed U L) (hs : L ⊆ D) (hc : L.card = U.card)
    (ha : G.adjusted L G.a = 3) : G.star (D \ L) G.a ⊆ G.cycEdges U D := by
  intro i hi
  obtain ⟨hd,ht⟩ := mem_star.mp hi
  obtain ⟨he,hn⟩ := mem_sdiff.mp hd
  refine mem_cycEdges.mpr ⟨mem_star.mpr ⟨he,ht⟩,L,?_,h,hc,ha⟩
  exact fun j hj => mem_erase.mpr ⟨fun ej => hn (ej ▸ hj),hs hj⟩

theorem rest_two (h : G.Failed U L) (hm : G.Minimum U) (hc : L.card = U.card)
    (ha : G.adjusted L G.a = 3) (hu : u ∈ U.erase G.a) :
    G.adjusted L u = 2 := by
  have hh := sum_erase_add U (G.adjusted L) h.root
  rw [adjusted_sum h,hc,ha] at hh
  have le := sum_le_sum (s := (U.erase G.a).erase u) (f := fun _ => 2)
    (g := G.adjusted L) (fun _ hw => adjusted_min h hm (mem_erase.mp (mem_erase.mp hw).2).2)
  rw [sum_const,smul_eq_mul] at le
  have he := sum_erase_add (U.erase G.a) (G.adjusted L) hu
  have := card_erase_add_one hu
  have := card_erase_add_one h.root
  have := adjusted_min h hm (mem_erase.mp hu).2
  omega

variable (b : V → ℝ)

def otherExcess (G : Cover V E I) (b : V → ℝ) (U : Finset V) (D : Finset E) :=
  ∑ v ∈ U.erase G.a, b v * (G.star (G.removable U D) v).card


end Cover
end
end NextMoment
