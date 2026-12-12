import StableMatching.JointProfile

/-!
For n ≥ 3 any prescribed laminar family with a spare label is compatible
with both minima at once. The extra size-two hypothesis below asks that
the sole other label form a singleton block, which is necessary as well.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Forest
variable {n : ℕ} {F : Family n} {s i j : Agent n} {A B : Finset (Agent n)}

private theorem third (hn : 3 ≤ n) (hi : i ≠ s) :
    ∃ j : Agent n, j ≠ s ∧ j ≠ i := by
  have hp : ((univ.erase s).erase i).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),
      card_erase_of_mem (mem_univ _)]
    simpa using (show 0 < n-1-1 by omega)
  obtain ⟨j,hj⟩ := hp
  exact ⟨j,(mem_erase.mp (mem_erase.mp hj).2).1,(mem_erase.mp hj).1⟩

/-- All members of a proper block of the modified market must lie
together in some proper prescribed cluster, pair by pair. -/
private theorem together (hs : Spare F s)
    (hn : 3 ≤ n ∨ ∀ i, i ≠ s → ({i} : Finset (Agent n)) ∈ F)
    (hb : (joint F s).Block A A) (ha : s ∉ A) (hi : i ∈ A) (hj : j ∈ A) :
    ∃ C ∈ F, s ∉ C ∧ i ∈ C ∧ j ∈ C := by
  rcases joint_near hb ha hi hj with rfl | h
  · have his : i ≠ s := fun he => ha (he ▸ hi)
    rcases hn with hn | hn
    · by_contra hnone
      have home : ∀ C ∈ F, i ∈ C → C = univ := by
        intro C hc hi'
        by_cases h : s ∈ C
        · exact hs C hc h
        exact False.elim (hnone ⟨C,hc,h,hi',hi'⟩)
      obtain ⟨k,hks,hki⟩ := third hn his
      have hk : k ∉ A := by
        intro h
        rcases joint_near hb ha hi h with he | ⟨C,hc,hsc,hic,_⟩
        · exact hki he.symm
        exact hsc (by rw [home C hc hic]; exact mem_univ _)
      have hbad := hb.2.2.2 i hi i hi k hk
      rw [ordinary_keep F i hks,ordinary_keep F i his] at hbad
      exact not_le_of_gt (uncovered F home hki) (Nat.le_of_succ_le_succ hbad.le)
    exact ⟨{i},hn i his,by simp [Ne.symm his],mem_singleton_self _,mem_singleton_self _⟩
  · exact h

theorem joint_exact (h : Tree F) (hs : Spare F s)
    (hn : 3 ≤ n ∨ ∀ i, i ≠ s → ({i} : Finset (Agent n)) ∈ F) :
    (joint F s).Block A B ↔ A = B ∧ A ∈ F := by
  constructor
  · intro hb
    obtain ⟨rfl,hfull⟩ := joint_aligned hb
    refine ⟨rfl,?_⟩
    by_cases ha : s ∈ A
    · rw [hfull ha]
      exact h.root
    have ne : ∀ i ∈ A, i ≠ s := fun _ hi he => ha (he ▸ hi)
    apply h.no_extra
    refine ⟨hb.1,rfl,?_,?_⟩
    · intro i hi j hj k hk
      obtain ⟨C,hc,hsc,hic,hjc⟩ := together hs hn hb ha hi hj
      by_cases hkc : k ∈ C
      · have hk' : k ≠ s := fun he => hsc (he ▸ hkc)
        have hbad := hb.2.2.1 i hi j hj k hk
        rw [top (ne i hi) (ne j hj) (joint_near hb ha hi hj),
          top (ne i hi) hk' (show Near F s i k from .inr ⟨C,hc,hsc,hic,hkc⟩)] at hbad
        exact hbad
      exact (h.block hc).2.2.1 i hic j hjc k hkc
    · intro i hi j hj k hk
      by_cases hks : k = s
      · subst k
        obtain ⟨C,hc,hsc,hic,hjc⟩ := together hs hn hb ha hi hj
        exact (h.block hc).2.2.2 i hic j hjc s hsc
      have hbad := hb.2.2.2 i hi j hj k hk
      rw [ordinary_keep F i hks,ordinary_keep F i (ne j hj)] at hbad
      exact Nat.lt_of_succ_lt_succ hbad
  · rintro ⟨rfl,hc⟩
    exact joint_block h hs hc

def JointMinimum (F : Family n) : Prop :=
  ∃ (I : Market n) (T : History n), I.DoublyPrime ∧ I.Terminal T ∧
    T.card = 2*n-1 ∧ I.states.card = 3*2^(n-1)-1 ∧
    ∀ A B, I.Block A B ↔ A = B ∧ A ∈ F

theorem joint_minimum (h : Tree F) (hs : Spare F s) (hn : 2 ≤ n)
    (hsize : 3 ≤ n ∨ ∀ i, i ≠ s → ({i} : Finset (Agent n)) ∈ F) :
    JointMinimum F := by
  obtain ⟨T,hp,ht,hq,hN⟩ := (joint_visits F s).optimum hn
  exact ⟨joint F s,T,hp,ht,hq,hN,fun _ _ => joint_exact h hs hsize⟩

end StableMatching.Forest
