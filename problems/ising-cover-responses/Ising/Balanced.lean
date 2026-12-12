import Ising.Switch

/-! Locating the terms which can actually contribute. -/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Data V A) {t : A → Bool} {D : Finset A}

/-- A balanced signing has a vanishing contribution. Even before we
identify its components this follows by isolation and positivity. -/
theorem balanced_cost (h : G.Balanced t D) (hne : D ≠ ∅) (F : Finset A) :
    G.cost t F D = 0 := by
  have hh := G.quotient_expansion t D
  conv at hh => lhs; arg 1; rw [← G.balanced_Z h]
  rw [Z_inv] at hh
  have hh' : (∑ B ∈ D.powerset.erase ∅, G.defectRatio t D B) = 0 :=
    (add_left_cancel (hh.symm.trans (add_zero 1).symm))
  have hz : G.defectRatio t D D = 0 := by
    ext k
    change atN k _ = atN k _
    rw [map_zero]
    refine le_antisymm ?_ (G.defectRatio_good t D D k k le_rfl)
    have hsum := congrArg (atN k) hh'
    rw [map_sum,map_zero] at hsum
    refine le_trans ?_ (le_of_eq hsum)
    exact single_le_sum (f:=fun B => atN k (G.defectRatio t D B))
      (fun B _ => G.defectRatio_good t D B k k le_rfl) (mem_erase.mpr ⟨hne,mem_powerset.mpr (Subset.refl _)⟩)
  have he : G.contact.far D D = ∅ := by
    ext a
    rw [iff_false_intro (by simp : a ∉ (∅ : Finset A)),iff_false]
    intro ha
    obtain ⟨ha',hn⟩ := G.contact.mem_far.mp ha
    exact hn a ha' (G.contact.self a)
  have h0 := congrArg (fun y => y * (G.lift t).Z (both D)) hz
  simp only [defectRatio,ratio,he,both,empty_product,empty_Z,one_mul,mul_assoc,inv_Z,mul_one,zero_mul] at h0
  have hv : summation (G.defect t D) = 0 := by
    unfold cost edgePart at h0
    simpa [he] using h0
  unfold cost edgePart
  rw [← avg_empty (G.lift t),avg_scale,avg_empty,hv,mul_zero]

end Ising.Data
