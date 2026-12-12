import NextMoment.Lollipop

/-! Closed edge sets contain the cycle. This determines the exact girth. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

variable {U D : Finset s.Node}

theorem stretch (p : s.Node → Prop) (h : ∀ i : s.Node, i.val+1 < s.d → p i → p (s.net.r i))
    {i j : s.Node} (hi : p i) (hj : j ∈ s.core) (hle : i.val ≤ j.val) : p j := by
  have hlt := s.core_mem.mp hj
  generalize he : j.val = n
  induction n generalizing j with
  | zero =>
    rwa [show j = i from Fin.ext (by omega)]
  | succ n ih =>
    by_cases hn : j = i
    · rwa [hn]
    have ne : j.val ≠ i.val := fun e => hn (Fin.ext e)
    let k : s.Node := ⟨n,by omega⟩
    have hk : k.val+1 < s.d := by dsimp [k]; omega
    have eq : s.net.r k = j := Fin.ext ((s.step hk).trans he.symm)
    have ek : k.val = n := rfl
    have pk := ih (j := k) (s.core_mem.mpr (by omega)) (by omega) (by omega) rfl
    exact eq ▸ h k hk pk

theorem on_core : s.net.On s.core s.core := by
  intro i hi
  refine ⟨hi,?_⟩
  rcases s.cases_core hi with he|rfl
  · rw [core_mem,s.step he]
    exact he
  rw [s.dest_end]
  exact s.joint_mem

theorem on_ring : s.net.On s.ringSet s.ringSet := by
  intro i hi
  refine ⟨hi,?_⟩
  obtain ⟨hc,hl⟩ := s.ring_mem.mp hi
  rcases s.cases_core (s.core_mem.mpr hc) with he|rfl
  · rw [ring_mem,s.step he]
    omega
  rw [s.dest_end,ring_mem]
  exact ⟨s.core_mem.mp s.joint_mem,le_rfl⟩

theorem closed (ho : s.net.On U U) (hne : U.Nonempty) : s.ringSet ⊆ U := by
  have stepU (i : s.Node) (_ : i.val+1 < s.d) (hi : i ∈ U) := (ho i hi).2
  have hw : ∃ v ∈ U, v ∈ s.core := by
    obtain ⟨i,hi⟩ := hne
    rcases s.cases_node i with hc|rfl|rfl
    · exact ⟨i,hi,hc⟩
    · exact ⟨s.root,s.dest_near ▸ (ho _ hi).2,s.root_mem⟩
    · have h : s.near ∈ U := s.dest_far ▸ (ho _ hi).2
      exact ⟨s.root,s.dest_near ▸ (ho _ h).2,s.root_mem⟩
  obtain ⟨i,hi,hc⟩ := hw
  have ep : s.endPt ∈ U :=
    s.stretch (· ∈ U) stepU hi s.end_mem (by
      have := s.core_mem.mp hc
      simp only [endPt]
      omega)
  have st : s.joint ∈ U := s.dest_end ▸ (ho _ ep).2
  intro j hj
  obtain ⟨hc,hl⟩ := s.ring_mem.mp hj
  exact s.stretch (· ∈ U) stepU st (s.core_mem.mpr hc) hl

theorem girth : s.net.GirthGE s.g := by
  intro U hn hu D ho
  by_contra! hle
  have hs : D ⊆ U := fun i hi => (ho i hi).1
  obtain rfl := eq_of_subset_of_card_le hs hle
  have := card_le_card (s.closed ho hn)
  rw [s.card_ring] at this
  omega

theorem girth_exact : ¬ s.net.GirthGE (s.g+1) := by
  intro h
  have hc := s.card_ring
  have := s.two
  exact (h s.ringSet (card_pos.mp (by omega)) (by omega) _ s.on_ring).false

end Shape
end
end NextMoment
