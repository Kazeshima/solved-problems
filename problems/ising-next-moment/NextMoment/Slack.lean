import NextMoment.CycleMass

/-! Marginal positivity, including the case of no parallel edges at a given neighbour. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) (t : Bool)

def slack (v : V) :=
  2 * (1 - G.vertex P A v) -
    G.rate (G.vertex P A) v t * ∑ i ∈ G.star (G.available A t) v, P.prob i

theorem product_le_of_subset (hs : L ⊆ D) :
    (∏ i ∈ D, P.b i) ≤ (∏ i ∈ L, P.b i) := by
  rw [← prod_sdiff hs]
  exact mul_le_of_le_one_left (P.mass_pos _).le (P.mass_le _)

theorem slack_pos (v : V) (hv : (G.star A v).Nonempty) :
    0 < G.slack P A t v := by
  let L := G.star (G.available A t) v
  have hs : L ⊆ G.star A v := star_mono (by cases t; exact Subset.rfl; exact star_sub)
  have he : G.vertex P A v ≤ ∏ i ∈ L, P.b i := product_le_of_subset P hs
  have hr : G.rate (G.vertex P A) v t ≤ ∏ i ∈ L, P.b i := by
    cases t
    · exact he
    · exact product_le_of_subset P star_sub
  have hpos : 0 ≤ ∑ i ∈ L, P.prob i := sum_nonneg fun i _ => (P.prob_pos i).le
  change 0 < 2 * (1-G.vertex P A v) - G.rate (G.vertex P A) v t * ∑ i ∈ L, P.prob i
  by_cases hn : L.Nonempty
  · have hh := P.drift_pos hn
    unfold Parameters.drift at hh
    linarith only [hh,he,mul_le_mul_of_nonneg_right hr hpos]
  · have hh := P.drift_pos hv
    have hu := mul_nonneg (G.vertex_pos P A v).le (sum_nonneg
      (s := G.star A v) (f := P.prob) (fun i _ => (P.prob_pos i).le))
    change 0 < 2 * (1-G.vertex P A v) - G.vertex P A v * ∑ i ∈ G.star A v, P.prob i at hh
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero,sub_zero]
    exact lt_of_lt_of_le hh (sub_le_self _ hu)

def groupMass := ∑ D ∈ G.group A U t, G.wt P A U D

def groupNext :=
  ∑ D ∈ G.group A U t, G.wt P A U D *
    (4 * (U.card + 1 : ℝ) - G.cost (G.vertex P A) U D)

def groupMargin :=
  2 * scale t * (1 - G.vertex P A G.a) + ∑ v ∈ U.erase G.a, G.slack P A t v

theorem groupMargin_lt (hn : (G.group A U t).Nonempty) :
    2 * scale t * (1 - G.vertex P A G.a) < G.groupMargin P A U t := by
  obtain ⟨D,hd⟩ := hn
  obtain ⟨hs,h,_⟩ := mem_group.mp hd
  obtain ⟨v,hv,hn⟩ := h.large G.a
  apply lt_add_of_pos_right
  exact sum_pos (fun i hi => G.slack_pos P A t i
      ((h.touched (mem_erase.mp hi).2).mono (star_mono hs)))
    ⟨v,mem_erase.mpr ⟨hn,hv⟩⟩

end Cover
end
end NextMoment
