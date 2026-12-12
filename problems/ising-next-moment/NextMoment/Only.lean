import NextMoment.Closed

/-! The first and second supports are unique and have exactly one obstructing edge set each. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

variable {U D : Finset s.Node}

theorem connect_core : s.net.Conn s.core s.core := by
  intro p hp j hj
  apply s.stretch (fun i => (p s.net.a ↔ p i)) _ (i := s.root) Iff.rfl hj (by simp [root])
  intro i hi hx
  exact hx.trans (hp i (s.core_mem.mpr (by omega)))

theorem connected : s.net.Conn univ univ := by
  intro p hp i _
  have aux : ∀ i ∈ s.core, p s.net.a ↔ p i :=
    s.connect_core p (fun i _ => hp _ (mem_univ i))
  have h : p s.net.a ↔ p s.near := by
    have := hp s.near (mem_univ _)
    rw [s.dest_near] at this
    exact this.symm
  rcases s.cases_node i with hc|rfl|rfl
  · exact aux i hc
  · exact h
  · have := hp s.far (mem_univ _)
    rw [s.dest_far] at this
    exact h.trans this.symm

theorem failed : s.net.Failed s.core s.core := by
  refine ⟨s.root_mem,s.on_core,s.connect_core,?_⟩
  intro f hf
  have move (i : s.Node) (hi : i.val+1 < s.d) (hx : f i = false) :
      f (s.net.r i) = false := by
    rw [hf.2 i (s.core_mem.mpr (by omega))]
    change (if i.val + 1 = s.d then twist else Equiv.refl Bool) (f i) = false
    simp [hi.ne,hx]
  have zero {i} (hi : i ∈ s.core) :=
    s.stretch (fun y => f y = false) move (i := s.root)
      (show f s.root = false from hf.1) hi (by simp [root])
  have he := hf.2 _ s.end_mem
  rw [s.dest_end,zero s.joint_mem] at he
  change false = (if s.endPt.val + 1 = s.d then twist else Equiv.refl Bool) (f s.endPt) at he
  have ht := s.two
  have := s.fit
  rw [zero s.end_mem,if_pos (by dsimp [endPt]; omega)] at he
  exact Bool.false_ne_true he

theorem failed_longer : s.net.Failed s.longer s.longer := by
  refine ⟨mem_insert_of_mem s.root_mem,?_,?_,?_⟩
  · intro i hi
    refine ⟨hi,?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · rw [s.dest_near]
      exact mem_insert_of_mem s.root_mem
    exact mem_insert_of_mem (s.on_core i hi).2
  · intro p hp v hv
    rcases mem_insert.mp hv with rfl|hv
    · have := hp s.near (mem_insert_self ..)
      rw [s.dest_near] at this
      exact this.symm
    exact s.connect_core p (fun j hj => hp _ (mem_insert_of_mem hj)) v hv
  · exact fun f hf => s.failed.clash f (hf.mono (subset_insert ..))

theorem failed_eq (h : s.net.Failed U D) : D = U := by
  obtain ⟨L,hs,_,hc⟩ := h.skeleton
  exact eq_of_subset_of_card_le (fun i hi => (h.edges i hi).1)
    (hc ▸ card_le_card hs)

theorem failed_core (h : s.net.Failed U D) : s.core ⊆ U := by
  obtain rfl := s.failed_eq h
  intro j hj
  exact s.stretch (· ∈ D) (fun i _ hi => (h.edges i hi).2)
    (i := s.root) h.root hj (by simp [root])

theorem first : s.net.First univ s.d := by
  refine ⟨?_,s.core,s.card_core,s.core,(mem_family univ).mpr ⟨subset_univ _,s.failed⟩⟩
  intro U hu D hd
  have := card_le_card (s.failed_core hd)
  rw [s.card_core] at this
  omega

theorem at_core (h : s.net.Failed U D) (hu : U.card = s.d) : U = s.core :=
  (eq_of_subset_of_card_le (s.failed_core h) (by rw [hu,s.card_core])).symm

theorem at_longer (h : s.net.Failed U D) (hu : U.card = s.d+1) : U = s.longer := by
  have hs := s.failed_core h
  have hn : s.near ∈ U := by
    by_contra ht
    have hv : U ⊆ s.core := by
      intro i hi
      rcases s.cases_node i with hc|rfl|rfl
      · exact hc
      · exact False.elim (ht hi)
      · have ho := h.edges
        rw [s.failed_eq h] at ho
        exact False.elim (ht (s.dest_far ▸ (ho _ hi).2))
    have := card_le_card hv
    rw [s.card_core,hu] at this
    omega
  exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hn,hs⟩)
    (by rw [hu]; exact s.card_longer.ge)).symm

end Shape
end
end NextMoment
