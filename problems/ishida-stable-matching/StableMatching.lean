import StableMatching.Frontier
import StableMatching.Events
import StableMatching.JointClassification
import StableMatching.Rigid
import StableMatching.PrimeEquality
import StableMatching.States

/-!
Extremal serial deferred acceptance.
Public source: Y. Ishida, arXiv:2610.05617v1, §§4 and 7 (A, C, D).

* `Market.Terminal.event_iff` and `Market.Terminal.no_event_cut_iff`
  give the exact component criterion.
* `lower_frontier` and `attain` give the minimum for each proposal total.
* `unrestricted` includes every total without a primeness constraint.
* `Market.Collision.layer_formula` gives the exact count by levels.
* `Market.fixed_total_iff` and `Market.sharp_prime` classify equality.
* `minimum_states`, `minimizer_iff` and `proposal_spectrum` answer A and C.
* `Forest.realization` and `Forest.joint_iff` treat labelled block families.
-/

open Finset
namespace StableMatching

/-- Among doubly prime markets, the state minimizers are precisely the
proposal minimizers whose first proposals occupy n−1 distinct receivers. -/
theorem minimizer_iff {n : ℕ} {I : Market n} {T : History n} (hn : 2 ≤ n)
    (hp : I.DoublyPrime) (ht : I.Terminal T) :
    I.states.card = 3 * 2^(n-1) - 1 ↔
      T.card = 2*n-1 ∧ (I.first.image Prod.snd).card = n-1 := by
  have hn' : 0 < n := by omega
  constructor
  · intro hm
    have hq := ((minimum_states hn').1 I T hp ht).2 hm
    exact ⟨hq,Market.one_collision ht hn hq.ge hm⟩
  · rintro ⟨hq,hd⟩
    have hs := ht.sparse hp.2 hn hq hd
    rw [hs.optimal hd ht, bound_eq_frontier hn' hq.ge, hq]
    simp [frontier]

end StableMatching
