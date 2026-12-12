import Ising.Product

/-!
For a fixed nonzero contribution D, every nonempty union of components
is unbalanced. Under the local intersection condition there is at most
one such nonempty union avoiding x.
-/
noncomputable section
namespace Ising.Data
open Finset
open scoped Classical

variable {V A : Type*} (G : Data V A) (t : A → Bool)
  [DecidableEq A] (F : Finset A) (x : V)

def Avoid (U : Finset A) : Prop := ¬ ∃ a ∈ U, G.incident a x

/-- After removing x no two disjoint negative cycles remain. -/
def LocalIntersection : Prop :=
  ∀ U ⊆ F, ∀ T ⊆ F, G.contact.Apart U T →
    G.Avoid x U → G.Avoid x T → G.Balanced t U ∨ G.Balanced t T

variable {G t F x} {U T D : Finset A}

theorem piece_difference (hu : U ∈ G.contact.pieces D) (ht : T ∈ G.contact.pieces D) :
    U \ T ∈ G.contact.pieces D := by
  obtain ⟨su,au⟩ := Contact.mem_pieces.mp hu
  obtain ⟨_,at'⟩ := Contact.mem_pieces.mp ht
  refine Contact.mem_pieces.mpr ⟨sdiff_subset.trans su,fun a ha b hb => ?_⟩
  obtain ⟨ua,ta⟩ := mem_sdiff.mp ha
  obtain ⟨db,ub⟩ := mem_sdiff.mp hb
  by_cases h : b ∈ T
  · exact at'.rev a (mem_sdiff.mpr ⟨su ua,ta⟩) b h
  · exact au a ua b (mem_sdiff.mpr ⟨db,fun u => ub (mem_sdiff.mpr ⟨u,h⟩)⟩)

variable [Fintype V] [DecidableEq V]

theorem unbalanced_piece (hd : D ⊆ F) (hn : G.defectRatio t F D ≠ 0)
    (hu : U ∈ (G.contact.pieces D).erase ∅) : ¬ G.Balanced t U := by
  intro hb
  obtain ⟨hne,hp⟩ := mem_erase.mp hu
  have he := G.ratio_mul t (G.contact.far_of_piece hd hp).2
  rw [union_sdiff_of_subset (Contact.mem_pieces.mp hp).1] at he
  apply hn
  rw [he,defectRatio,G.balanced_cost hb hne F,zero_mul,zero_mul]

theorem unique_avoiding (h : G.LocalIntersection t F x) (hd : D ⊆ F)
    (hn : G.defectRatio t F D ≠ 0) (hu : U ∈ (G.contact.pieces D).erase ∅)
    (ht : T ∈ (G.contact.pieces D).erase ∅) (au : G.Avoid x U) (at' : G.Avoid x T) : U ⊆ T := by
  intro a ha
  by_contra ht'
  have hu' := (mem_erase.mp hu).2
  have tp := Contact.mem_pieces.mp (mem_erase.mp ht).2
  have su := (Contact.mem_pieces.mp hu').1
  have hup : U \ T ∈ (G.contact.pieces D).erase ∅ :=
    mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨a,mem_sdiff.mpr ⟨ha,ht'⟩⟩,
      piece_difference hu' (mem_erase.mp ht).2⟩
  have sep : G.contact.Apart (U \ T) T :=
    tp.2.rev.mono (sdiff_subset_sdiff su (Subset.refl T)) (Subset.refl T)
  have au' : G.Avoid x (U \ T) := by
    rintro ⟨a',ha',hi⟩
    exact au ⟨_,(mem_sdiff.mp ha').1,hi⟩
  exact (h _ (sdiff_subset.trans (su.trans hd)) _ (tp.1.trans hd) sep au' at').elim
    (unbalanced_piece hd hn hup) (unbalanced_piece hd hn ht)

variable (G t F x)

def reduced (U : Finset A) : S :=
  if G.Avoid x U then G.g (G.contact.far F U) x else 0

def allowance (D : Finset A) : S :=
  G.defectRatio t F D * (G.g F x - ∑ U ∈ (G.contact.pieces D).erase ∅, G.reduced F x U)

theorem allowance_good (h : G.LocalIntersection t F x) (hd : D ⊆ F) (k : ℕ) :
    Good k (G.allowance t F x D) := by
  unfold allowance
  by_cases hn : G.defectRatio t F D = 0
  · rw [hn,zero_mul]; exact Good.zero
  apply (G.defectRatio_good t F D k).mul
  by_cases h0 : ∃ U ∈ (G.contact.pieces D).erase ∅, G.Avoid x U
  · obtain ⟨U,hu,au⟩ := h0
    rw [sum_eq_single_of_mem U hu, reduced, if_pos au]
    · exact (G.bounds k).state (G.contact.far_sub F U) x
    intro T ht hne
    refine if_neg (fun at' => hne (Subset.antisymm ?_ ?_))
    · exact unique_avoiding h hd hn ht hu at' au
    · exact unique_avoiding h hd hn hu ht au at'
  push_neg at h0
  have hz : ∀ U ∈ (G.contact.pieces D).erase ∅, G.reduced F x U = 0 :=
    fun U hu => if_neg (h0 U hu)
  rw [sum_eq_zero hz,sub_zero]
  exact (G.bounds k).good _ _

end Ising.Data
