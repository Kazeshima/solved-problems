import SparseWH.BoxCount

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

theorem overlap (h : ¬ Same a b c d) (hi : i ∈ D.S a b) (hi' : i ∈ D.S c d) :
    2 ≤ (D.S a b ∩ D.S c d).card := by
  obtain ⟨j,hj,hj',hj''⟩ := D.together h hi hi'
  have he : ({j,i} : Finset Idx) ⊆ D.S a b ∩ D.S c d :=
    insert_subset (mem_inter.mpr ⟨hj',hj''⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hi,hi'⟩))
  simpa [hj] using card_le_card he

theorem Box.more (p : D.Box i a b c d e) : 4 ≤ (D.S a d).card := by
  have hm (j : Idx) (hj : j ∈ D.S b c) : D.Matching j :=
    (p.whole j).resolve_right (fun h => p.no_alt h hj)
  have hc : ∃ j ∈ D.S b c, j ∈ D.S a d := by
    by_contra! h
    have hu := D.few p.ae (D.S b c) (by
      intro j hj
      have hh : D.Matching j := hm j hj
      exact ((choices p.toPent hh hj (p.blocks hh hj)).resolve_left
        (fun ha => h j hj ha.1)).2)
    have := D.enough p.bc
    omega
  have hd : ∃ j ∈ D.S a d, j ∈ D.S a a := by
    by_contra! h
    have hu := D.few p.ad (D.S a d) (by
      intro j hj
      have hh : D.Matching j := (p.whole j).resolve_right (fun he => he.miss p.ad hj)
      obtain ⟨x,hx,hx',hw⟩ := D.swap hh (h j hj)
      rwa [hh p.ad hx hj hx'])
    have := D.enough p.ad
    omega
  obtain ⟨j,hj,hj'⟩ := hc
  obtain ⟨k,hk,hk'⟩ := hd
  have h1 := overlap (by simp [Same,p.ab,p.ad,p.ac]) hj' hj
  have h2 := overlap (by simp [Same,p.ad.symm]) hk hk'
  have he : Disjoint (D.S a d ∩ D.S b c) (D.S a d ∩ D.S a a) := by
    rw [disjoint_left]
    intro u hu hv
    have ht := (mem_inter.mp hu).2
    exact p.blocks (hm _ ht) ht (mem_inter.mp hv).2
  have hu : (D.S a d ∩ D.S b c) ∪ (D.S a d ∩ D.S a a) ⊆ D.S a d :=
    union_subset inter_subset_left inter_subset_left
  have ht := card_le_card hu
  rw [card_union_of_disjoint he] at ht
  omega

theorem Box.impossible (p : D.Box i a b c d e) : False := by
  obtain ⟨j,hj,pj⟩ := p.repeat_support
  have sub : ({j,i} : Finset Idx) ⊆ D.boxes a :=
    insert_subset (in_boxes pj.isolate) (singleton_subset_iff.mpr (in_boxes p.isolate))
  have hl := card_le_card sub
  simp [hj] at hl
  have := p.count
  have := D.enough p.ab
  have := D.enough p.ac
  have := p.more
  have := p.reverse.more
  omega

theorem all_match (D : Family) (i : Idx) : D.Matching i := by
  rcases D.matching_or_box i with h|⟨a,b,c,d,e,p⟩
  · exact h
  exact p.impossible.elim

end Family

end Five

end SparseWH
