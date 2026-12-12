import Ising.Pin

/-! Regroup two successively chosen corrections by their union. -/
noncomputable section
namespace Ising.Contact
open Finset
open scoped Classical

variable {A : Type*} [DecidableEq A] (K : Contact A)
  {F D U T : Finset A}

theorem far_union (F D U : Finset A) :
    K.far F (D ∪ U) = K.far (K.far F D) U := by
  ext a
  simp only [mem_far,mem_union,or_imp,forall_and, and_assoc]

theorem boundary_union (ht : T ⊆ K.far F U) :
    F \ (U ∪ T ∪ K.far F (U ∪ T)) =
    F \ (U ∪ K.far F U) ∪ (K.far F U \ (T ∪ K.far (K.far F U) T)) := by
  rw [far_union]
  ext a
  have ht' : a ∈ T → a ∈ K.far F U := fun h => ht h
  have hu' : a ∈ K.far F U → a ∉ U :=
    fun h => disjoint_left.mp (K.apart_far F U).disj.symm h
  have hh : a ∈ K.far F U → a ∈ F := fun h => K.far_sub _ _ h
  have hhh : a ∈ K.far (K.far F U) T → a ∈ K.far F U := fun h => K.far_sub _ _ h
  simp only [mem_sdiff,mem_union]
  tauto

theorem regroup {R : Type*} [AddCommMonoid R] (F : Finset A)
    (f : Finset A → Finset A → R) :
    (∑ U ∈ F.powerset.erase ∅, ∑ T ∈ (K.far F U).powerset, f U T) =
      ∑ D ∈ F.powerset.erase ∅, ∑ U ∈ (K.pieces D).erase ∅, f U (D \ U) := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => ⟨z.1 ∪ z.2,z.1⟩)
    (fun z _ => ⟨z.2,z.1 \ z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U,T⟩ h
    obtain ⟨hu,ht⟩ := mem_sigma.mp h
    obtain ⟨hne,hs⟩ := mem_erase.mp hu
    obtain ⟨h1,h2⟩ := K.piece_of_far (mem_powerset.mp hs) (mem_powerset.mp ht)
    refine mem_sigma.mpr ⟨mem_erase.mpr ⟨?_,mem_powerset.mpr h1⟩,mem_erase.mpr ⟨hne,h2⟩⟩
    exact fun h0 => hne (union_eq_empty.mp h0).1
  · rintro ⟨D,U⟩ h
    obtain ⟨hd,hu⟩ := mem_sigma.mp h
    obtain ⟨hne,hs⟩ := mem_erase.mp hu
    obtain ⟨h1,h2⟩ := K.far_of_piece (mem_powerset.mp (mem_erase.mp hd).2) hs
    exact mem_sigma.mpr ⟨mem_erase.mpr ⟨hne,mem_powerset.mpr h1⟩,mem_powerset.mpr h2⟩
  · rintro ⟨U,T⟩ h
    have ht : T ⊆ K.far F U := mem_powerset.mp (mem_sigma.mp h).2
    have hd := ((K.apart_far F U).mono (Finset.Subset.refl U) ht).disj
    dsimp only
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
  · rintro ⟨D,U⟩ h
    have hs : U ⊆ D := (mem_pieces.mp (mem_erase.mp (mem_sigma.mp h).2).2).1
    dsimp only
    rw [union_sdiff_of_subset hs]
  · rintro ⟨U,T⟩ h
    have ht : T ⊆ K.far F U := mem_powerset.mp (mem_sigma.mp h).2
    have hd := ((K.apart_far F U).mono (Finset.Subset.refl U) ht).disj
    dsimp only
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
end Ising.Contact
