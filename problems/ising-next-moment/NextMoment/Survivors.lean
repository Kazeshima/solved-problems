import NextMoment.Residual

/-! The residual terms are in bijection with exactly the options bounded by the graph estimate. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

def spelling (D L : Finset E) := ordinarySet (D \ L) L

theorem spelling_inj (h : L ⊆ D) (h' : L' ⊆ D') (he : spelling D L = spelling D' L') :
    D = D' ∧ L = L' := by
  have he₁ : D \ L = D' \ L' := by
    ext i
    rw [← primary_mem (D := D \ L) (L := L),← primary_mem (D := D' \ L') (L := L')]
    exact (show primary i ∈ spelling D L ↔ primary i ∈ spelling D' L' by rw [he])
  have he₂ : L = L' := by
    ext i
    rw [← extra_mem (D := D \ L),← extra_mem (D := D' \ L')]
    exact (show extra i ∈ spelling D L ↔ extra i ∈ spelling D' L' by rw [he])
  have hd := sdiff_union_of_subset h
  rw [he₁,he₂,sdiff_union_of_subset h'] at hd
  exact ⟨hd.symm,he₂⟩

theorem spelling_mem (hu : u ∈ U) (hd : D ∈ G.family A U) (hl : L ∈ G.options D u) :
    spelling D L ∈ G.residual A U u := by
  obtain ⟨hs,h⟩ := (mem_family A).mp hd
  obtain ⟨ht,hv⟩ := mem_options.mp hl
  have ha := ht.trans (star_mono hs)
  have he := sdiff_union_of_subset (ht.trans star_sub)
  have hh : G.Failed U ((D \ L) ∪ L) := by rw [he]; exact h
  refine mem_residual.mpr ⟨union_subset_union (image_mono primary (sdiff_subset.trans hs))
    (image_mono extra ha),hard_failed hh hu,(survives_iff hh hu ha disjoint_sdiff.symm).mp ?_⟩
  rw [he]
  exact hv

theorem residual_spelling (hu : u ∈ U) (h : H ∈ G.residual A U u) :
    ∃ D ∈ G.family A U, ∃ L ∈ G.options D u, spelling D L = H := by
  obtain ⟨hs,ho,hn⟩ := mem_residual.mp h
  obtain ⟨D,hd,L,hl,rfl⟩ := ordinary_decompose hs
  have he : G.Failed U (D ∪ L) := by
    have hh := (Model.double G A u).failed (insert_subset_insert none hs) ho
    rw [twice_image hu,projected_double hd (hl.trans star_sub)] at hh
    exact hh
  have dis : Disjoint D L := by
    apply disjoint_left.mpr
    intro i hi hj
    exact hn (both_failed he hu hi hj (mem_star.mp (hl hj)).2)
  have hL : L ⊆ G.star (D ∪ L) u :=
    fun _ hi => mem_star.mpr ⟨mem_union_right _ hi,(mem_star.mp (hl hi)).2⟩
  refine ⟨D ∪ L,(mem_family A).mpr ⟨union_subset hd (hl.trans star_sub),he⟩,L,
    mem_options.mpr ⟨hL,(survives_iff he hu hl dis).mpr hn⟩,?_⟩
  have eq : (D ∪ L) \ L = D := by
    ext i
    by_cases hi : i ∈ L
    · simp [hi,disjoint_right.mp dis hi]
    · simp [hi]
  rw [spelling,eq]

theorem spelling_weight (w : E → ℝ) (hl : L ⊆ D) :
    (∏ k ∈ spelling D L, slotWeights nameOf w k) = ∏ i ∈ D, w i := by
  have hd : Disjoint ((D \ L).image primary) (L.image extra) := by
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    simp [primary,extra] at hk'
  rw [spelling,ordinarySet,prod_union hd,prod_image primary_inj.injOn,prod_image extra_inj.injOn]
  exact prod_sdiff hl

end Cover
end
end NextMoment
