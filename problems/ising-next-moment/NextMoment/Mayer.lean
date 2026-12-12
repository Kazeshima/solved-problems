import NextMoment.Pinned

/-! Labelled Mayer formula, with one pinned root and arbitrary signed edge weights. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open scoped Classical in
def clusterSum (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ) (S : Finset V) :=
  (∏ v ∈ insert G.a S, b v) *
  ∑ D ∈ G.clusters A (insert G.a S), if ∃ f, G.Section D f then ∏ i ∈ D, w i else 0

variable (A : Finset E) (b : V → ℝ) (w : E → ℝ)
  [DecidableEq I] [Fintype I] [Fintype V]

theorem connected_sum (ha : G.a ∉ S) :
    (∑ f ∈ assignments G.x S, G.connected A b w (insert G.a S) f) =
    G.clusterSum A b w S := by
  classical
  unfold connected clusterSum
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro D hd
  rw [pinned_prod w ha (mem_clusters.mp hd).2.1 (mem_clusters.mp hd).2.2]
  split_ifs <;> rfl

def moment (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ) (T : Finset V) :=
  ∑ f ∈ assignments G.x T, G.boltz A b w T f

theorem separate (ha : G.a ∉ T) (hs : S ⊆ T) :
    (∑ f ∈ assignments G.x T,
      G.connected A b w (insert G.a S) f * G.boltz A b w (T \ S) f) =
    G.clusterSum A b w S * G.moment A b w (T \ S) := by
  have ha' := not_mem_mono hs ha
  have he : T = S ∪ (T \ S) := (union_sdiff_of_subset hs).symm
  rw [congrArg (assignments G.x) he,assign_union _ disjoint_sdiff,← connected_sum A b w ha',
    moment,sum_mul_sum]
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  congr 1
  · apply connected_congr
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i
      simp only [patch,if_neg ha',mem_assignments.mp hf _ ha',
        mem_assignments.mp hg _ (not_mem_mono sdiff_subset ha)]
    · exact if_pos h
  · exact boltz_congr A b w (fun _ hi => if_neg (mem_sdiff.mp hi).2)

theorem mayer (ha : G.a ∉ T) :
    (∑ f ∈ assignments G.x T, G.boltz A b w (insert G.a T) f) =
      conv (G.clusterSum A b w) (G.moment A b w) T := by
  simp_rw [boltz_split A b w ha]
  rw [sum_comm]
  exact sum_congr rfl (fun S hs => separate A b w ha (mem_powerset.mp hs))

end Cover
end
end NextMoment
