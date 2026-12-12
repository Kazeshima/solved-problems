import NextMoment.Expansion

/-! On a connected slot set the sheet of the root determines every other sheet. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable [DecidableEq I] [Fintype I] [Fintype V] {f g : V → I}

theorem edge_congr (w : E → ℝ) (ho : G.On U D)
    (h : ∀ i ∈ U, f i = g i) (e : E) (he : e ∈ D) :
    G.edge w f e = G.edge w g e := by
  simp only [edge,h _ (ho e he).1,h _ (ho e he).2]

theorem boltz_congr (A : Finset E) (b : V → ℝ) (w : E → ℝ)
    (h : ∀ i ∈ U, f i = g i) : G.boltz A b w U f = G.boltz A b w U g := by
  unfold boltz
  congr 1
  apply prod_congr rfl
  exact fun e he => congrArg (1 + ·) (edge_congr w inside_on h e he)

theorem connected_congr (A : Finset E) (b : V → ℝ) (w : E → ℝ)
    (h : ∀ i ∈ U, f i = g i) : G.connected A b w U f = G.connected A b w U g := by
  unfold connected
  congr 1
  apply sum_congr rfl
  exact fun D hd => prod_congr rfl (edge_congr w (mem_clusters.mp hd).2.1 h)

theorem pinned_unique (_ha : G.a ∉ S) (hc : G.Conn (insert G.a S) D)
    (hf : G.Section D f) (hg : G.Section D g)
    (mf : f ∈ assignments G.x S) (mg : g ∈ assignments G.x S) : f = g := by
  funext v
  by_cases hv : v ∈ S
  · exact hc.unique hf hg v (mem_insert_of_mem hv)
  · exact (mem_assignments.mp mf v hv).trans (mem_assignments.mp mg v hv).symm

theorem section_restrict (ho : G.On (insert G.a S) D) (hf : G.Section D f) :
    G.Section D (restrictTo G.x S f) := by
  have he (v) (hv : v ∈ insert G.a S) : restrictTo G.x S f v = f v := by
    rcases mem_insert.mp hv with h|h
    · subst v
      simp [restrictTo,hf.1]
    · exact if_pos h
  refine ⟨(he _ (mem_insert_self ..)).trans hf.1,fun i hi => ?_⟩
  rw [he _ (ho i hi).1,he _ (ho i hi).2,hf.2 i hi]

open scoped Classical in
theorem edge_prod (w : E → ℝ) (ha : G.a ∉ S) (hf : f ∈ assignments G.x S) (D : Finset E) :
    (∏ i ∈ D, G.edge w f i) = if G.Section D f then ∏ i ∈ D, w i else 0 := by
  have h := mem_assignments.mp hf G.a ha
  unfold edge
  rw [prod_ite_zero]
  simp [Section,h]

open scoped Classical in
theorem pinned_prod (w : E → ℝ) (ha : G.a ∉ S) (ho : G.On (insert G.a S) D)
    (hc : G.Conn (insert G.a S) D) :
    (∑ f ∈ assignments G.x S, ∏ i ∈ D, G.edge w f i) =
      if ∃ f, G.Section D f then ∏ i ∈ D, w i else 0 := by
  split
  next h =>
    obtain ⟨f,hf⟩ := h
    have hg := section_restrict ho hf
    have mg := restrict_mem G.x S f
    rw [sum_eq_single_of_mem _ mg]
    · rw [edge_prod w ha mg,if_pos hg]
    · intro z hz hn
      rw [edge_prod w ha hz,if_neg (fun h => hn (pinned_unique ha hc h hg hz mg))]
  next h =>
    apply sum_eq_zero
    intro f hf
    rw [edge_prod w ha hf,if_neg (fun hh => h ⟨f,hh⟩)]

end Cover
end
end NextMoment
