import SparseWH.Quadrangle

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Hollow

variable {V : Type} [Fintype V] {M : Mat V}

namespace Model

variable (h : Model M)

include h

/-- The subgraph reached from a degree-two row is bipartite, with the
    neighbors of a as one part. Its two-step neighbors cannot spread farther. -/
theorem local_pair {v a b : V} (hab : a ≠ b) (hN : N M v = {a,b}) :
    ∃ B, Disjoint (N M a) B ∧
      (∀ x ∈ N M a, N M x ⊆ B) ∧ (∀ y ∈ B, N M y ⊆ N M a) := by
  let A := N M a
  let B := A.biUnion (N M)
  have he := h.twins hN
  have hv : v ∈ A := h.flip (by simp [hN])
  refine ⟨B,?_,?_,?_⟩
  · rw [disjoint_left]
    intro c hc hb
    obtain ⟨x,hx,hcx⟩ := mem_biUnion.mp hb
    have hca := h.ne hc
    have hcb : c ≠ b := h.ne (he ▸ hc : c ∈ N M b)
    obtain ⟨y,hy,hyc,hyx⟩ := h.square hca.symm hx (h.flip hcx)
    have hcv : c ∉ N M v := by simp [hN,hca,hcb]
    have hxv : x ≠ v := fun e => hcv (e ▸ hcx)
    have hyv : y ≠ v := fun e => hcv (e ▸ h.flip hyc)
    have ef := h.full hx hy hv hyx.symm hxv hyv
    have hx' := h.ne hcx
    have hy' := (h.ne hyc).symm
    have hv' : c ≠ v := by
      intro e
      have hvc : x ∈ N M v := e ▸ h.flip hcx
      have hxb : x ≠ b := h.ne (he ▸ hx : x ∈ N M b)
      simp [hN,h.ne hx,hxb] at hvc
    simp [ef,hx',hy',hv'] at hc
  · intro x hx c hc
    exact mem_biUnion.mpr ⟨x,hx,hc⟩
  intro c hc z hz
  obtain ⟨x,hx,hcx⟩ := mem_biUnion.mp hc
  by_cases hca : c=a
  · exact hca ▸ hz
  by_cases hcb : c=b
  · subst c
    exact he.symm ▸ hz
  have hx' : x ∈ N M a := hx
  have hxb : x ∈ N M b := he ▸ hx'
  have ef := h.full (h.flip hx') (h.flip hxb) hcx hab (Ne.symm hca) (Ne.symm hcb)
  by_cases hzx : z=x
  · exact hzx.symm ▸ hx
  obtain ⟨w,hw,hwz,hwc⟩ := h.square (Ne.symm hzx) hcx (h.flip hz)
  have hw' : w=a ∨ w=b := by simpa [ef,hwc] using hw
  rcases hw' with rfl|rfl
  · exact h.flip hwz
  rw [he]
  exact h.flip hwz

end Model

end Hollow

end SparseWH
