import NextMoment.Mayer

/-! Comparison with the one-sheet network leaves exactly the obstructed clusters. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

def base (G : Cover V E I) : Cover V E Unit :=
  ⟨G.l,G.r,G.loopless,fun _ => Equiv.refl _,G.a,()⟩

theorem base_clusters (G : Cover V E I) (A : Finset E) (U : Finset V) :
    G.base.clusters A U = G.clusters A U := by
  ext D
  rw [mem_clusters,mem_clusters]
  rfl

theorem base_section (G : Cover V E I) (D : Finset E) :
    ∃ f, G.base.Section D f := ⟨fun _ => (),rfl,fun _ _ => rfl⟩

def defect (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ) (U : Finset V) :=
  (∏ v ∈ U, b v) * ∑ D ∈ G.family A U, ∏ i ∈ D, w i

theorem cluster_loss (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ) (S : Finset V) :
    G.base.clusterSum A b w S - G.clusterSum A b w S = G.defect A b w (insert G.a S) := by
  classical
  have he (U : Finset V) (ha : G.a ∈ U) :
      G.family A U = (G.clusters A U).filter (fun D => ¬ ∃ f, G.Section D f) := by
    ext D
    rw [mem_family,mem_filter,mem_clusters]
    constructor
    · exact fun h => ⟨⟨h.1,h.2.edges,h.2.conn⟩,fun ⟨f,hf⟩ => h.2.clash f hf⟩
    · exact fun h => ⟨h.1.1,ha,h.1.2.1,h.1.2.2,fun f hf => h.2 ⟨f,hf⟩⟩
  unfold clusterSum defect
  have hr : G.base.a = G.a := rfl
  rw [hr,base_clusters,he _ (mem_insert_self ..),sum_filter,← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro D _
  rw [if_pos (G.base_section D)]
  split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,sub_self,sub_zero]

theorem defect_mass (G : Cover V E I) (A : Finset E) (P : Parameters E) (U : Finset V) :
    G.defect A (G.vertex P A) P.tau U = G.mass P A U := by
  rw [defect,mul_sum]
  rfl

theorem defect_eq_zero (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ)
    (h : ∀ D ⊆ A, ¬ G.Failed U D) : G.defect A b w U = 0 := by
  have he : G.family A U = ∅ := by
    ext D
    simp only [not_mem_empty,iff_false]
    intro hd
    exact h D ((mem_family A).mp hd).1 ((mem_family A).mp hd).2
  simp [defect,he]

end Cover
end
end NextMoment
