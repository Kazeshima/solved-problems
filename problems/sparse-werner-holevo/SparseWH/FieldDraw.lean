import SparseWH.Field
import SparseWH.Drawing

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Field

open Ports

variable {X : Type} [DecidableEq X] (P : Network X)

/-- Each slot comes from the unique directed strip through its two sites. -/
theorem directed (hs : separated P) (a b : X × Bool) (h : P.turn a.1 = b.1) :
    ∃ k, Same a b (P.edge k).1 (P.edge k).2 ∧
      (tag P k).fits (chart P a b) ∧
      2 * (chart P a b).inner (chart P a b) = 1 + pick (a = b) := by
  have hn : a ≠ b := fun he => P.no_loop h (congrArg Prod.fst he)
  refine ⟨(a.1,a.2,b.2),?_,?_,?_⟩
  · exact Or.inl ⟨rfl, by simp [Network.edge,h]⟩
  · simp only [chart,h,↓reduceIte,Network.label,Network.edge,tag,arrow]
    exact Axis.fits _ _ _ _ _
  rw [pick_no hn,add_zero,chart,if_pos h,arrow]
  exact Axis.weight (by rw [← h]; exact hs _) _ _ _

def drawing [Fintype X] (hs : separated P) : Drawing (tag P) P.edge where
  chart := chart P
  symm := symm P
  gram := by
    intro t z hz
    simp_rw [value]
    exact ((Axis.weave_good (dense P) t P.turn (P.waves t z)
      (fun _ => vertex_unit t hz _)).gauge (P.wavesAt t z) (fun _ => vertex_unit t hz _)).gram
  source := by
    intro a b hab
    by_cases h : P.turn a.1 = b.1
    · exact directed P hs a b h
    by_cases k : P.turn b.1 = a.1
    · obtain ⟨i,he,hu,hw⟩ := directed P hs b a k
      rw [symm]
      refine ⟨i,?_,hu,by simpa [eq_comm] using hw⟩
      rcases he with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inr ⟨f,e⟩
      exact Or.inl ⟨f,e⟩
    simp [chart,h,k] at hab

end Field

end SparseWH
