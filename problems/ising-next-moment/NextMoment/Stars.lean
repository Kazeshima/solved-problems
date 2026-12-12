import NextMoment.OnlySum

/-! The incident edge sets at the distinguished vertex and on the added path. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

def kappa : ℕ := if s.g = s.d then 2 else 1

theorem kappa_cases : s.kappa = 1 ∨ s.kappa = 2 := by
  unfold kappa
  split <;> simp

theorem joint_iff : s.joint = s.root ↔ s.g = s.d := by
  have := s.fit
  simp only [root,joint,Fin.ext_iff,Fin.val_zero]
  omega

theorem root_count : (s.net.star s.core s.root).card = s.kappa := by
  have eq (i : s.Node) (hi : i ∈ s.core) :
      s.net.r i = s.root ↔ i = s.endPt ∧ s.g = s.d := by
    rcases s.cases_core hi with he|rfl
    · have hnot : i ≠ s.endPt := by simp only [ne_eq,endPt,Fin.ext_iff]; omega
      have hh := s.step he
      refine iff_of_false ?_ (fun h => hnot h.1)
      intro h
      rw [h] at hh
      simp [root] at hh
    · rw [s.dest_end,s.joint_iff]
      simp
  by_cases hg : s.g = s.d
  · have hs : s.net.star s.core s.root = {s.root,s.endPt} := by
      ext i
      rw [mem_star,mem_insert,mem_singleton]
      change i ∈ s.core ∧ (i = s.root ∨ _) ↔ _
      constructor
      · intro h
        simp only [eq i h.1,hg,and_true] at h
        exact h.2
      · rintro (rfl|rfl)
        · exact ⟨s.root_mem,Or.inl rfl⟩
        · exact ⟨s.end_mem,Or.inr (s.dest_end.trans (s.joint_iff.mpr hg))⟩
    have ne : s.root ≠ s.endPt := by
      have := s.two
      simp only [ne_eq,root,endPt,Fin.ext_iff,Fin.val_zero]
      omega
    rw [hs,card_pair ne,kappa,if_pos hg]
  · have hs : s.net.star s.core s.root = {s.root} := by
      ext i
      rw [mem_star,mem_singleton]
      change i ∈ s.core ∧ (i = s.root ∨ _) ↔ _
      exact ⟨fun h => h.2.resolve_right (fun k => hg ((eq i h.1).mp k).2),by
        rintro rfl; exact ⟨s.root_mem,Or.inl rfl⟩⟩
    rw [hs,card_singleton,kappa,if_neg hg]

theorem root_full : s.net.star univ s.root = insert s.near (s.net.star s.core s.root) := by
  ext i
  rw [mem_star,and_iff_right (mem_univ _),mem_insert,mem_star]
  rcases s.cases_node i with hc|rfl|rfl
  · have ne := ne_of_mem_of_not_mem hc s.near_out
    simp [hc,ne]
  · exact iff_of_true (Or.inr s.dest_near) (Or.inl rfl)
  · have := s.two
    have := s.fit
    have fne : s.far ≠ s.near := by simp [far,near,Fin.ext_iff]
    have n0 : s.near ≠ s.root := by simp only [ne_eq,near,root,Fin.ext_iff,Fin.val_zero]; omega
    have f0 : s.far ≠ s.root := by simp [root,far,Fin.ext_iff]
    exact iff_of_false (not_or.mpr ⟨f0,fun h => n0 (s.dest_far.symm.trans h)⟩)
        (not_or.mpr ⟨fne,fun h => s.far_out h.1⟩)

theorem near_full : s.net.star univ s.near = {s.near,s.far} := by
  ext i
  rw [mem_star,and_iff_right (mem_univ _),mem_insert,mem_singleton]
  rcases s.cases_node i with hc|rfl|rfl
  · have he := ne_of_mem_of_not_mem (s.on_core i hc).2 s.near_out
    exact iff_of_false (not_or.mpr ⟨ne_of_mem_of_not_mem hc s.near_out,he⟩)
      (not_or.mpr ⟨ne_of_mem_of_not_mem hc s.near_out,ne_of_mem_of_not_mem hc s.far_out⟩)
  · exact iff_of_true (Or.inl rfl) (Or.inl rfl)
  · exact iff_of_true (Or.inr s.dest_far) (Or.inr rfl)

theorem other_star {v : s.Node} (hv : v ∈ s.core.erase s.root) :
    s.net.star univ v = s.net.star s.core v := by
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  refine Subset.antisymm ?_ (star_mono (subset_univ _))
  intro i hi
  obtain ⟨_,ht⟩ := mem_star.mp hi
  rcases s.cases_node i with hc|rfl|rfl
  · exact mem_star.mpr ⟨hc,ht⟩
  · exact False.elim (ht.elim (ne_of_mem_of_not_mem hv s.near_out).symm
      (fun he => hne (he.symm.trans s.dest_near)))
  · exact False.elim (ht.elim (ne_of_mem_of_not_mem hv s.far_out).symm
      (fun he => (ne_of_mem_of_not_mem hv s.near_out) (he.symm.trans s.dest_far)))

end Shape
end
end NextMoment
