import NextMoment.Physical

/-! Girth and simplicity corollaries. The edge labels need not be oriented consistently. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

variable [Fintype E]

/-- Every rooted region smaller than g has fewer internal bonds than sites.
This follows in particular if the base graph has girth at least g. -/
def Sparse (G : Cover V E I) (g : ℕ) :=
  ∀ (U : Finset V), G.a ∈ U → U.card < g → ∀ D, G.On U D → D.card < U.card

theorem First.of_sparse {g : ℕ} (h : G.First univ d) (hg : G.Sparse g) : g ≤ d := by
  obtain ⟨U,hu,D,hd⟩ := h.witness
  obtain ⟨L,_,hl,he⟩ := ((mem_family univ).mp hd).2.skeleton
  by_contra! hsmall
  exact (hg U hl.root (hu ▸ hsmall) L hl.edges).ne he

theorem Sparse.compare {g k : ℕ} (hg : G.Sparse g) (hk : k ≤ g+1) :
    G.base.q P univ k ≤ G.q P univ k := by
  rcases G.dichotomy P with he|⟨d,h,_⟩
  · rw [he]
  · have := h.of_sparse hg
    exact h.through P (by omega)

theorem Sparse.equal {g k : ℕ} (hg : G.Sparse g) (hk : k < g) :
    G.q P univ k = G.base.q P univ k := by
  rcases G.dichotomy P with he|⟨d,h,_⟩
  · rw [he]
  · exact h.equal P k (hk.trans_le (h.of_sparse hg))

def Simple (G : Cover V E I) :=
  Function.Injective (fun i => ({G.l i, G.r i} : Finset V))

theorem Simple.sparse (h : G.Simple) : G.Sparse 3 := by
  intro U ha hu D ho
  have hp := card_pos.mpr (show U.Nonempty from ⟨G.a,ha⟩)
  have he (i) (hi : i ∈ D) :
      ({G.l i,G.r i} : Finset V) = U := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨(ho i hi).1,singleton_subset_iff.mpr (ho i hi).2⟩
    · rw [card_pair (G.loopless i)]
      omega
  by_cases hn : D.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hc : D.card ≤ 1 := card_le_one.mpr (fun j hj k hk => h ((he j hj).trans (he k hk).symm))
    rw [← he i hi,card_pair (G.loopless i)]
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact hp

theorem Simple.through_four (h : G.Simple) (k : ℕ) (hk : k ≤ 4) :
    G.base.q P univ k ≤ G.q P univ k :=
  h.sparse.compare P hk

end Cover
end
end NextMoment
