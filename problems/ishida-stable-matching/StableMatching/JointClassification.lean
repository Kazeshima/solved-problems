import StableMatching.Joint
import StableMatching.Spare
import StableMatching.Equality

/-!
For any positive size the exact labelled block family occurs on a doubly
prime profile precisely when the root has a spare label and, in size
two, a singleton child. Every compatible family occurs at both minima.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Forest
variable {n : ℕ} {F : Family n}

/-- Compatibility with double primeness, without restrictions on Q or N. -/
def Compatible (F : Family n) : Prop :=
  ∃ I : Market n, I.DoublyPrime ∧ ∀ A B, I.Block A B ↔ A = B ∧ A ∈ F

def Admissible (F : Family n) : Prop :=
  (∃ s, Spare F s) ∧ (n = 2 → ∃ i, ({i} : Finset (Agent n)) ∈ F)

private theorem size_one {G : Family 1} (h : Tree G) : JointMinimum G := by
  obtain ⟨I,he⟩ := realization h
  have hp : I.DoublyPrime := by
    apply Market.doublyPrime_iff.mpr
    intro S hs hne
    obtain ⟨p,hp⟩ := hs
    exact False.elim (hne (eq_univ_of_forall (fun q =>
      (show p = q from Subsingleton.elim _ _) ▸ hp)))
  obtain ⟨T,ht⟩ := I.terminal_exists
  have hq : T.card = 1 := by
    have := ht.floor hp.2 (by decide)
    have h' := ht.ceiling
    omega
  have hN := (Market.fixed_total_iff (by decide) ht).mpr (.inl hq)
  rw [hq] at hN
  exact ⟨I,T,hp,ht,by omega,hN,he⟩

theorem compatible_necessary (h : Tree F) (hp : Compatible F) : Admissible F := by
  obtain ⟨I,hp,he⟩ := hp
  refine ⟨(input_iff_spare h he).mp hp.1,?_⟩
  intro hn
  subst n
  obtain ⟨i,j,hb⟩ := singleton_two hp
  exact ⟨i,((he _ _).mp hb).2⟩

theorem admissible_joint (h : Tree F) (ha : Admissible F) : JointMinimum F := by
  obtain ⟨⟨s,hs⟩,h2⟩ := ha
  have hn := s.isLt
  by_cases hone : n = 1
  · subst n
    exact size_one h
  refine joint_minimum h hs (by omega) ?_
  by_cases hlarge : 3 ≤ n
  · exact .inl hlarge
  right
  intro i hi
  obtain ⟨j,hj⟩ := h2 (by omega)
  have hjs : j ≠ s := by
    intro he
    have hu := hs _ hj (mem_singleton.mpr he.symm)
    have hc := congrArg card hu
    simp at hc
    omega
  have hc : (univ.erase s).card = 1 := by
    rw [card_erase_of_mem (mem_univ _)]
    simpa using (show n-1 = 1 by omega)
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have aux (a : Agent n) (ha : a ≠ s) : a = p :=
    mem_singleton.mp (show a ∈ ({p} : Finset (Agent n)) by
      rw [←hp]; exact mem_erase.mpr ⟨ha,mem_univ _⟩)
  rwa [(aux i hi).trans (aux j hjs).symm]

theorem joint_iff (h : Tree F) :
    (Compatible F ↔ Admissible F) ∧ (JointMinimum F ↔ Admissible F) := by
  have hj : JointMinimum F → Compatible F := by
    rintro ⟨I,_,hp,_,_,_,he⟩
    exact ⟨I,hp,he⟩
  exact ⟨⟨compatible_necessary h,hj ∘ admissible_joint h⟩,
    ⟨compatible_necessary h ∘ hj,admissible_joint h⟩⟩

end StableMatching.Forest
