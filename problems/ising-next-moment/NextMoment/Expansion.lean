import NextMoment.Component

/-! Mayer expansion at fixed sheet assignment. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

def pieces (G : Cover V E I) (A : Finset E) (T S : Finset V) :=
  G.clusters A (insert G.a S) ×ˢ (G.inside A (T \ S)).powerset

theorem mem_pieces :
    (⟨S,(D,L)⟩ : (_ : Finset V) × Finset E × Finset E) ∈ T.powerset.sigma (G.pieces A T) ↔
      G.Piece A T S D L := by
  simp only [mem_sigma,mem_powerset,pieces,mem_product]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.sub,h.root,h.rest⟩⟩

theorem expansion (A : Finset E) (w : E → ℝ) (ha : G.a ∉ T) :
    (∏ i ∈ G.inside A (insert G.a T), (1 + w i)) =
      ∑ S ∈ T.powerset, (∑ D ∈ G.clusters A (insert G.a S), ∏ i ∈ D, w i) *
        ∏ i ∈ G.inside A (T \ S), (1 + w i) := by
  simp_rw [prod_one_add,sum_mul_sum]
  let F (z : Finset E × Finset E) := (∏ i ∈ z.1, w i) * ∏ i ∈ z.2, w i
  have aux (S : Finset V) : (∑ z ∈ G.pieces A T S, F z) =
      ∑ D ∈ G.clusters A (insert G.a S), ∑ L ∈ (G.inside A (T \ S)).powerset,
        (∏ i ∈ D, w i) * ∏ i ∈ L, w i := sum_product ..
  simp_rw [← aux]
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => z.2.1 ∪ z.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨S,D,L⟩ h
    exact mem_powerset.mpr (mem_pieces.mp h).total
  · rintro ⟨S,D,L⟩ h ⟨R,K,M⟩ k he
    obtain ⟨rfl,rfl,rfl⟩ := (mem_pieces.mp h).unique ha (mem_pieces.mp k) he
    rfl
  · intro K hk
    obtain ⟨S,D,L,h,he⟩ := piece_exists (mem_powerset.mp hk)
    exact ⟨⟨S,D,L⟩,mem_pieces.mpr h,he⟩
  · rintro ⟨S,D,L⟩ h
    exact (prod_union ((mem_pieces.mp h).apart ha)).symm

variable [DecidableEq I]

def edge (G : Cover V E I) (w : E → ℝ) (f : V → I) (i : E) :=
  if f (G.r i) = G.lift i (f (G.l i)) then w i else 0

def boltz (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ) (U : Finset V) (f : V → I) :=
  (∏ v ∈ U, b v) * ∏ i ∈ G.inside A U, (1 + G.edge w f i)

def connected (G : Cover V E I) (A : Finset E) (b : V → ℝ) (w : E → ℝ)
    (U : Finset V) (f : V → I) :=
  (∏ v ∈ U, b v) * ∑ D ∈ G.clusters A U, ∏ i ∈ D, G.edge w f i

theorem boltz_split (A : Finset E) (b : V → ℝ) (w : E → ℝ) (ha : G.a ∉ T) (f : V → I) :
    G.boltz A b w (insert G.a T) f =
      ∑ S ∈ T.powerset, G.connected A b w (insert G.a S) f * G.boltz A b w (T \ S) f := by
  rw [boltz,expansion A _ ha,mul_sum]
  apply sum_congr rfl
  intro S hs
  have hu : insert G.a T = insert G.a S ∪ (T \ S) := by
    rw [insert_union,union_sdiff_of_subset (mem_powerset.mp hs)]
  rw [hu,prod_union (split_disjoint ha S)]
  unfold boltz connected
  ring

end Cover
end
end NextMoment
