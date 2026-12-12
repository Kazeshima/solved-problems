import SparseWH.Combine

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {d n : ℕ} {V W R : Type} [Fintype V] [Fintype W] [Fintype R]

theorem thin_pull (T : Table V R) (e : W ≃ V)
    (h : ∀ i, Sparse d (T.entry i)) (i) : Sparse d ((T.pull e).entry i) := by
  intro a
  change width (T.entry i (e a) ∘ e) ≤ _
  rw [width_comp]
  exact h i (e a)

theorem one : Achieves 1 1 := by
  apply Witness.achieves (by decide)
  refine ⟨_,_,diagonal (Fin 1) (by simp),thin_diagonal _, ?_, by simp⟩
  intro a b
  exact Subsingleton.elim _ _

open Matching

theorem thin_matching (X : Type) [Fintype X] (i) :
    Sparse 1 ((Matching.unitary X).entry i) := by
  intro a
  exact sparse_single (mate a) (fun b hb => if_neg (Ne.symm hb))

theorem all_sites_even (t : ℕ) : Witness (Site t) 1 := by
  let T (i : Color t) := (Matching.unitary (Edge t)).pull (iso i).symm
  apply finish (diagonal (Site t) (by simp [Site])) T (thin_diagonal _)
    (fun i => thin_pull _ _ (thin_matching _))
  · intro a b
    by_cases hab : a=b
    · exact Or.inl hab
    obtain ⟨i,z,rfl,rfl⟩ := all_sites a b hab
    refine Or.inr ⟨i,?_⟩
    change mate ((iso i).symm (iso i z)) = (iso i).symm (iso i (mate z))
    simp
  simp [Site,Edge,Color,ZMod.card]
  ring

theorem even (hn : 0 < n) (he : n%2=0) : Achieves n 1 := by
  let t := (n-2)/2
  apply Witness.achieves hn
  apply (all_sites_even t).congr
  exact Fintype.equivOfCardEq (by simp [Site,Color,ZMod.card]; omega)

end SparseWH
