import MaximizerStructure.Survivors
import MaximizerStructure.Full

/-!
For a justified insertion each lifted state has weakly larger counters.
For a sole bidder's offer the entire old set of proposer-counter vectors
is preserved and at least one new vector appears.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

/-- The pointer part of the reachable state set. -/
def vectors (I : Market n) : Finset (Agent n → ℕ) := I.states.image pointers

@[simp] theorem vectors_card (I : Market n) : I.vectors.card = I.states.card := by
  apply card_image_of_injOn
  intro X hx Y hy he
  exact Reach.pointer_inj (mem_states.mp hx) (mem_states.mp hy) he

namespace Move

variable (m : I.Move T f g)
include m

/-- The shadow alone preserves every counter. -/
theorem counters (hx : I.Reach X) : pointers (lower f g X) = pointers X := by
  by_cases hn : f ∈ X
  · have hl : lower f g X = insert g (X.erase f) := by
      conv => lhs; rw [← insert_erase hn]
      rw [lower,image_insert,show shadow f g f = g by simp [shadow]]
      exact congrArg (insert g) (same_lower g (by simp))
    have hg : g ∉ X.erase f := fun h => m.unused hx (mem_erase.mp h).2
    funext p
    have hu := pointers_step (show f ∉ X.erase f by simp) p
    rw [insert_erase hn] at hu
    rw [hl,pointers_step hg,m.same,← hu]
  · rw [same_lower g hn]

theorem larger (hx : I.Reach X) (p : Agent n) :
    pointers X p ≤ pointers (lift f g X) p := by
  rw [← m.counters hx]
  exact pointers_mono (lower_lift _ _ _) _

theorem vectors_strict (hs : Sole T f) :
    I.vectors ⊂ (I.insertOffer f g).vectors := by
  constructor
  · intro v hv
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
    have hr := mem_states.mp hx
    exact mem_image.mpr ⟨_,mem_states.mpr (m.lower_in_states hs hr),m.counters hr⟩
  · intro h
    have hu := card_le_card h
    rw [vectors_card,vectors_card] at hu
    exact (not_lt_of_ge hu) (m.growth (hs.safe m.stop _))

end Move

/-- Inclusion maximality of the counter set already forces full
coverage at every sole receiver. -/
theorem Sole.exhausts_of_maximal (hs : Sole T f) (ht : I.Terminal T)
    (h : ∀ J : Market n, ¬ I.vectors ⊂ J.vectors) : Exhausts T f.1 := by
  intro t
  by_contra ht'
  have m : I.Move T f (f.1,t) := ⟨ht,hs.held I,ht',rfl⟩
  exact h _ (m.vectors_strict hs)

theorem Terminal.prime_of_maximal (ht : I.Terminal T) (hn : 0 < n)
    (h : ∀ J : Market n, ¬ I.vectors ⊂ J.vectors) : I.DoublyPrime := by
  obtain ⟨_,hs⟩ := ht.sole_exists hn
  exact doublyPrime_iff.mpr ((hs.exhausts_of_maximal ht h).prime ht)

end StableMatching.Market
