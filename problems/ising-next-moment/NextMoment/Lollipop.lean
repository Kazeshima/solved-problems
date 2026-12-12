import NextMoment.Unicyclic

/-! An explicit double cover of a cycle with a stem and a two-edge pendant path. -/

namespace NextMoment
structure Shape where
  d : ℕ
  g : ℕ
  two : 2 ≤ g
  fit : g ≤ d

noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

abbrev Node := Fin (s.d+2)

def root : s.Node := 0
def joint : s.Node := ⟨s.d-s.g,by omega⟩
def endPt : s.Node := ⟨s.d-1,by omega⟩
def near : s.Node := ⟨s.d,by omega⟩
def far : s.Node := ⟨s.d+1,by omega⟩

def dest (i : s.Node) : s.Node :=
  if h : i.val + 1 < s.d then ⟨i.val + 1,by omega⟩
  else if i.val < s.d then s.joint
  else if i.val = s.d then s.root else s.near

def twist : Equiv.Perm Bool := ⟨(!·),(!·),fun b => by simp,fun b => by simp⟩

def net : Cover s.Node s.Node Bool where
  l := id
  r := s.dest
  lift i := if i.val + 1 = s.d then twist else Equiv.refl Bool
  a := s.root
  x := false
  loopless i := by
    have := s.two
    have := s.fit
    change i ≠ s.dest i
    unfold dest
    split_ifs <;> simp only [root,joint,near,ne_eq,Fin.ext_iff,Fin.val_zero] <;> omega

def core : Finset s.Node := univ.filter (fun v => v.val < s.d)
def ringSet : Finset s.Node := s.core.filter (fun v => s.d-s.g ≤ v.val)
def longer : Finset s.Node := insert s.near s.core

@[simp] theorem core_mem {i : s.Node} : i ∈ s.core ↔ i.val < s.d := by simp [core]
@[simp] theorem ring_mem {i : s.Node} :
    i ∈ s.ringSet ↔ i.val < s.d ∧ s.d-s.g ≤ i.val := by simp [ringSet]

theorem root_mem : s.root ∈ s.core := by
  have := s.two
  have := s.fit
  simp only [core_mem,root,Fin.val_zero]
  omega

theorem end_mem : s.endPt ∈ s.core := by
  have := s.two
  have := s.fit
  simp only [core_mem,endPt]
  omega

theorem joint_mem : s.joint ∈ s.core := by
  have := s.two
  have := s.fit
  simp only [core_mem,joint]
  omega

@[simp] theorem near_out : s.near ∉ s.core := by simp [near]
@[simp] theorem far_out : s.far ∉ s.core := by simp [far]

@[simp] theorem dest_near : s.net.r s.near = s.root := by
  change s.dest _ = _
  simp [dest,near]

@[simp] theorem dest_far : s.net.r s.far = s.near := by
  change s.dest _ = _
  simp [dest,far,show ¬ s.d + 1 + 1 < s.d by omega]

theorem dest_end : s.net.r s.endPt = s.joint := by
  have := s.two
  have := s.fit
  change s.dest _ = _
  simp only [dest,endPt]
  split_ifs <;> first | rfl | omega

theorem step {i : s.Node} (hi : i.val + 1 < s.d) :
    (s.net.r i).val = i.val+1 := by
  change (s.dest _).val = _
  simp [dest,hi]

theorem cases_node (i : s.Node) : i ∈ s.core ∨ i = s.near ∨ i = s.far := by
  simp only [near,far,core_mem,Fin.ext_iff]
  omega

theorem cases_core {i : s.Node} (hi : i ∈ s.core) : i.val+1 < s.d ∨ i = s.endPt := by
  rw [core_mem] at hi
  simp only [endPt,Fin.ext_iff]
  omega

theorem card_core : s.core.card = s.d := by
  rw [← card_range s.d]
  exact card_bij (fun i _ => i.val) (fun _ h => mem_range.mpr (s.core_mem.mp h))
    (fun _ _ _ _ he => Fin.ext he) (fun i hi =>
      ⟨⟨i,(mem_range.mp hi).trans (by omega)⟩,s.core_mem.mpr (mem_range.mp hi),rfl⟩)

theorem card_ring : s.ringSet.card = s.g := by
  have := s.fit
  rw [← card_range s.g]
  refine card_bij (fun i _ => i.val - (s.d-s.g)) ?_ ?_ ?_
  · intro i hi
    have := s.ring_mem.mp hi
    exact mem_range.mpr (by dsimp only; omega)
  · intro i hi j hj he
    have := s.ring_mem.mp hi
    have := s.ring_mem.mp hj
    dsimp only at he
    exact Fin.ext (by omega)
  · intro n hn
    have := mem_range.mp hn
    refine ⟨⟨s.d-s.g+n,by omega⟩,s.ring_mem.mpr ?_,?_⟩ <;> dsimp only <;> omega

theorem card_longer : s.longer.card = s.d+1 := by
  rw [longer,card_insert_of_not_mem s.near_out,s.card_core]

end Shape
end
end NextMoment
