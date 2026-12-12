import NextMoment.Multiplicity

/-! The effect of inserting an extra edge label. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {S : Finset E}

theorem restrict_options (he : e ∉ D) (hs : S ∈ G.options (insert e D) u) :
    S.erase e ∈ G.options D u := by
  obtain ⟨sub,ok⟩ := mem_options.mp hs
  have ne (i : E) (hi : i ∈ D) : i ≠ e := fun h => he (h ▸ hi)
  apply mem_options.mpr
  constructor
  · intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hd,ht⟩ := mem_star.mp (sub hi')
    exact mem_star.mpr ⟨(mem_insert.mp hd).resolve_left hne,ht⟩
  · exact ok.restrict (subset_insert ..) (fun i hi => by simp [ne i hi])

theorem insert_remote (he : e ∉ D) (ht : ¬ G.Touch u e) :
    G.options (insert e D) u ⊆ G.options D u := by
  intro S hs
  have notin : e ∉ S := fun h => ht (mem_star.mp ((mem_options.mp hs).1 h)).2
  simpa only [erase_eq_of_not_mem notin] using restrict_options he hs

theorem insert_incident (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U)
    (he : e ∉ D) (ht : G.Touch u e) (ho : G.l e ∈ U ∧ G.r e ∈ U) :
    G.factor u * (G.options (insert e D) u).card ≤
    G.factor u * (G.options D u).card + 2 := by
  classical
  let A := (G.options D u).filter (fun S => S ∈ G.options (insert e D) u)
  let B := (G.options D u).filter (fun S => insert e S ∈ G.options (insert e D) u)
  have old : A ∪ B ⊆ G.options D u :=
    union_subset (filter_subset ..) (filter_subset ..)
  have extra := fork_count h hm hu he ht ho (A ∩ B)
    (fun _ hs => (mem_filter.mp (mem_inter.mp hs).1).1)
    (fun _ hs => ⟨(mem_filter.mp (mem_inter.mp hs).1).2,(mem_filter.mp (mem_inter.mp hs).2).2⟩)
  have sub : G.options (insert e D) u ⊆ A ∪ B.image (insert e) := by
    intro S hs
    have hr := restrict_options he hs
    by_cases hS : e ∈ S
    · exact mem_union_right _ (mem_image.mpr
        ⟨S.erase e,mem_filter.mpr ⟨hr,by rwa [insert_erase hS]⟩,insert_erase hS⟩)
    · rw [erase_eq_of_not_mem hS] at hr
      exact mem_union_left _ (mem_filter.mpr ⟨hr,hs⟩)
  have le : (G.options (insert e D) u).card ≤ A.card + B.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [← card_union_add_card_inter] at le
  apply (Nat.mul_le_mul_left (G.factor u) le).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card old)) extra

theorem extension_cost (h : G.Failed U L) (hm : G.Minimum U) (hu : u ∈ U)
    (ho : G.On U D) (hs : L ⊆ D) :
    G.factor u * (G.options D u).card ≤ G.factor u * (G.options L u).card +
      2 * (G.star (D \ L) u).card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases eq : L = D
    · subst L
      exact Nat.le_add_right ..
    obtain ⟨i,hi,sub⟩ := ssubset_iff_exists_subset_erase.mp
      (show L ⊂ D from ⟨hs,fun h => eq (Subset.antisymm hs h)⟩)
    have ho' := ho.mono (erase_subset i D)
    have hi' : i ∉ L := fun hin => not_mem_erase _ _ (sub hin)
    have step := ih _ (erase_ssubset hi) ho' sub
    have idel : G.star (D.erase i \ L) u = (G.star (D \ L) u).erase i := by
      ext t
      simp only [mem_star,mem_sdiff,mem_erase]
      simp only [and_assoc]
    rw [idel] at step
    by_cases ht : G.Touch u i
    · have hmore := insert_incident (h.enlarge sub ho') hm hu (not_mem_erase i D) ht (ho i hi)
      rw [insert_erase hi] at hmore
      have hh := card_erase_add_one (mem_star.mpr
        (show i ∈ D \ L ∧ G.Touch u i from ⟨mem_sdiff.mpr ⟨hi,hi'⟩,ht⟩))
      omega
    · have hmore := card_le_card (insert_remote (not_mem_erase i D) ht)
      rw [insert_erase hi] at hmore
      have hn : i ∉ G.star (D \ L) u := fun h => ht (mem_star.mp h).2
      rw [erase_eq_of_not_mem hn] at step
      exact le_trans (Nat.mul_le_mul_left _ hmore) step

end Cover
end
end NextMoment
