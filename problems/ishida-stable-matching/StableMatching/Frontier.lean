import StableMatching.Chain
import StableMatching.Blocks

/-!
Extremal statements for every positive size, including a one-agent
market. The global minimum is the left endpoint of the lower frontier.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching

variable {n q : ℕ}

theorem lower_frontier {I : Market n} {T : History n} (hn : 0 < n)
    (hp : I.DoublyPrime) (ht : I.Terminal T) :
    2*n-1 ≤ T.card ∧ T.card ≤ n*(n-1)+1 ∧ frontier n T.card ≤ I.states.card := by
  have hf := ht.floor hp.2 hn
  exact ⟨hf, ht.ceiling, by rw [← bound_eq_frontier hn hf]; exact ht.state_lower⟩

private theorem unit_market :
    ∃ (I : Market 1) (T : History 1), I.DoublyPrime ∧ I.Terminal T ∧
      T.card = 1 ∧ I.states.card = frontier 1 1 := by
  let I : Market 1 := {
    ask := fun _ => 0
    keep := fun _ => 0
    ask_inj := fun _ _ => Subsingleton.elim _ _
    keep_inj := fun _ _ => Subsingleton.elim _ _
  }
  obtain ⟨T, ht⟩ := I.terminal_exists
  have hp : I.Prime := by
    intro S hs hn
    obtain ⟨p,hp⟩ := hs
    exact False.elim (hn (eq_univ_of_forall (fun q =>
      (show p = q from Subsingleton.elim _ _) ▸ hp)))
  have hb := Market.doublyPrime_iff.mpr hp
  obtain ⟨h1,h2,h3⟩ := lower_frontier (by decide) hb ht
  have hcard : T.card = 1 := by omega
  rw [hcard] at h3
  have hs : I.states ⊆ T.powerset := by
    intro Y hy
    exact mem_powerset.mpr (ht.contains (mem_filter.mp hy).2)
  have hc := card_le_card hs
  rw [card_powerset,hcard] at hc
  exact ⟨I, T, hb, ht, hcard, le_antisymm hc h3⟩

/-- Attainment of the entire lower frontier. -/
theorem attain (hn : 0 < n) (hl : 2*n-1 ≤ q) (hu : q ≤ n*(n-1)+1) :
    ∃ (I : Market n) (T : History n), I.DoublyPrime ∧ I.Terminal T ∧
      T.card = q ∧ I.states.card = frontier n q := by
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m = 0
    · subst m
      have hq : q = 1 := by omega
      subst q
      exact unit_market
    rw [Nat.add_sub_cancel] at hu
    let W : Wheel := ⟨m, by omega, q-1, by omega, by omega⟩
    have hs : W.stop+1 = q := Nat.sub_add_cancel (by omega)
    have hlow : 2*W.m ≤ W.stop := by dsimp [W]; omega
    refine ⟨W.market, W.segment (W.stop+1), Market.doublyPrime_iff.mpr (W.prime hlow),
      W.terminal, (W.segment_card (le_refl _)).trans hs, ?_⟩
    exact (W.states_eq hlow).trans (congrArg (frontier (m+1)) hs)

/-- Exact minimum at each proposal total without the primeness constraint. -/
theorem unrestricted (hn : 0 < n) :
    (∀ (I : Market n) (T : History n), I.Terminal T →
      n ≤ T.card ∧ T.card ≤ n*(n-1)+1 ∧ bound n (T.card-n) ≤ I.states.card) ∧
    (n ≤ q → q ≤ n*(n-1)+1 →
      ∃ (I : Market n) (T : History n), I.Terminal T ∧
        T.card = q ∧ I.states.card = bound n (q-n)) := by
  constructor
  · intro I T ht
    have := card_le_card ht.first_subset
    rw [Market.first_card] at this
    exact ⟨this, ht.ceiling, ht.state_lower⟩
  intro hl hu
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m = 0
    · subst m
      have hq : q = 1 := by omega
      obtain ⟨I, T, _, ht, hc, heq⟩ := unit_market
      exact ⟨I, T, ht, hc.trans hq.symm, by rw [heq, hq]; decide⟩
    rw [Nat.add_sub_cancel] at hu
    let W : Wheel := ⟨m, by omega, q-1, by omega, by omega⟩
    have hs : W.stop+1 = q := Nat.sub_add_cancel (by omega)
    exact ⟨W.market, W.segment (W.stop+1), W.terminal,
      (W.segment_card (le_refl _)).trans hs, W.states_bound.trans
        (congrArg (fun x => bound (m+1) (x-(m+1))) hs)⟩

/-- Ishida, §7 C. Every integer between the two classical endpoints
occurs on a doubly prime instance. -/
theorem proposal_spectrum (hn : 0 < n) :
    (∃ (I : Market n) (T : History n), I.DoublyPrime ∧ I.Terminal T ∧ T.card = q)
      ↔ 2*n-1 ≤ q ∧ q ≤ n*(n-1)+1 := by
  constructor
  · rintro ⟨I,T,hp,ht,rfl⟩
    exact ⟨ht.floor hp.2 hn, ht.ceiling⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨I,T,hp,ht,hq,_⟩ := attain hn hl hu
    exact ⟨I,T,hp,ht,hq⟩

/-- Ishida, §7 A. Equality in the state bound forces equality in the
proposal bound, and the two bounds are attained together. -/
theorem minimum_states (hn : 0 < n) :
    (∀ (I : Market n) (T : History n), I.DoublyPrime → I.Terminal T →
      3 * 2^(n-1) - 1 ≤ I.states.card ∧
      (I.states.card = 3 * 2^(n-1) - 1 → T.card = 2*n-1)) ∧
    ∃ (I : Market n) (T : History n), I.DoublyPrime ∧ I.Terminal T ∧
      T.card = 2*n-1 ∧ I.states.card = 3 * 2^(n-1) - 1 := by
  constructor
  · intro I T hp ht
    obtain ⟨hl,_,h⟩ := lower_frontier hn hp ht
    unfold frontier at h
    omega
  · have hu : 2*n-1 ≤ n*(n-1)+1 := by
      by_cases he : n = 1
      · subst n; decide
      have h := Nat.mul_le_mul_right (n-1) (show 2 ≤ n by omega)
      omega
    obtain ⟨I,T,hp,ht,hq,hs⟩ := attain hn (le_refl _) hu
    exact ⟨I,T,hp,ht,hq, by simpa [frontier] using hs⟩

end StableMatching
