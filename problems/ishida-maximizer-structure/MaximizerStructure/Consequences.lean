import MaximizerStructure.Augment
import MaximizerStructure.Boost
import MaximizerStructure.Bounds
import MaximizerStructure.Gain
import StateMaximum.Maximum

/-!
The unrestricted maximum in the companion package. All positive
sizes are included. The shifted product inequality starts at total
size four, and the threshold and uniform nonnegative integer shift
are both sharp.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum
variable {n a b : ℕ} {I : Market n} {T : History n} {f : Event n}

theorem optimal_protected (h : I.states.card = maximum n) (ht : I.Terminal T) :
    I.Protected T :=
  ht.protected_of_optimal (fun J => (le_maximum J).trans h.ge)

/-- Every maximizer is doubly prime. It has a unique full proposer
and unique sole offer. The latter is present only at termination. -/
theorem maximizing_structure (hn : 0 < n) (h : I.states.card = maximum n)
    (ht : I.Terminal T) :
    I.DoublyPrime ∧ (∀ Z ⊆ T, Z.Nonempty → Z ≠ T → ¬ I.EventCut Z) ∧
    (∃! p, Exhausts T p) ∧ (∃! e, Sole T e) ∧
    (∀ e, Sole T e → ∀ X, I.Reach X → (e ∈ X ↔ X = T)) := by
  have hp := optimal_protected h ht
  exact ⟨hp.doublyPrime ht hn,hp.no_event_cut ht hn,hp.unique_row ht hn,
    hp.unique_offer ht hn,fun _ hs _ hx => hp.last_only ht hs hx⟩

theorem maximum_prime (hn : 0 < n) :
    ∃ I : Market n, I.DoublyPrime ∧ I.states.card = maximum n := by
  obtain ⟨A,ha⟩ := maximum_attained n
  obtain ⟨U,hu⟩ := A.terminal_exists
  exact ⟨A,(maximizing_structure hn ha hu).1,ha⟩

/-- A non-full sole bidder gives at least one unit of deficit per
receiver it did not address. -/
theorem deficit_bound (ht : I.Terminal T) (hs : Sole T f) :
    n - pointers T f.1 ≤ maximum n - I.states.card := by
  obtain ⟨J,_,_,_,_,_,_,_,_,h⟩ := hs.complete ht
  have := le_maximum J
  omega

/-- Product improvement at every pair of positive sizes. -/
theorem product_gain (ha : 0 < a) (hb : 0 < b) :
    maximum a * maximum b + floorReward a (maximum a) +
      floorReward b (maximum b) + 1 ≤ maximum (a+b) := by
  obtain ⟨A,hA⟩ := maximum_attained a
  obtain ⟨B,hB⟩ := maximum_attained b
  obtain ⟨X,hx⟩ := A.terminal_exists
  obtain ⟨Y,hy⟩ := B.terminal_exists
  obtain ⟨K,hk⟩ := Protected.combine hx hy ha hb
    (optimal_protected hA hx) (optimal_protected hB hy)
  rw [hA,hB] at hk
  exact hk.trans (le_maximum _)

theorem product_strict (ha : 0 < a) (hb : 0 < b) :
    maximum a * maximum b < maximum (a+b) := by
  have := product_gain ha hb
  omega

theorem M_one : maximum 1 = 2 := by
  obtain ⟨A,hA⟩ := maximum_attained 1
  rw [← hA]
  exact le_antisymm (one_upper A) A.binary_states

theorem M_two : maximum 2 = 5 := by
  obtain ⟨A,hA⟩ := maximum_attained 2
  have h := product_strict (a := 1) (b := 1) (by decide) (by decide)
  rw [M_one,show 1+1 = 2 by rfl] at h
  have := two_upper A
  omega

theorem M_three : 15 ≤ maximum 3 ∧ maximum 3 ≤ 16 := by
  obtain ⟨A,hA⟩ := maximum_attained 3
  have h := product_gain (a := 1) (b := 2) (by decide) (by decide)
  rw [M_one,M_two,show 1+2 = 3 by rfl] at h
  exact ⟨h,hA ▸ three_upper A⟩

theorem M_four : 52 ≤ maximum 4 ∧ maximum 4 ≤ 64 := by
  obtain ⟨A,hA⟩ := maximum_attained 4
  exact ⟨identical4_lower.trans (le_maximum _),hA ▸ four_upper A⟩

/-- The state maximum plus one is supermultiplicative from total
size four on. -/
theorem shifted_product (ha : 0 < a) (hb : 0 < b) (hsize : 4 ≤ a+b) :
    (maximum a + 1) * (maximum b + 1) ≤ maximum (a+b) + 1 := by
  by_cases hh : a = 2 ∧ b = 2
  · obtain ⟨rfl,rfl⟩ := hh
    rw [M_two,show 2+2 = 4 by rfl]
    have := M_four.1
    omega
  have hl := product_gain ha hb
  have hua : a ≤ 1 → maximum a = 2 := by
    intro h
    rw [show a = 1 by omega,M_one]
  have hub : b ≤ 1 → maximum b = 2 := by
    intro h
    rw [show b = 1 by omega,M_one]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  unfold floorReward at hl
  split_ifs at hl <;> omega

theorem small_failure :
    maximum (1+1) + 1 < (maximum 1 + 1) * (maximum 1 + 1) ∧
    maximum (1+2) + 1 < (maximum 1 + 1) * (maximum 2 + 1) := by
  rw [show 1+1 = 2 by rfl,show 1+2 = 3 by rfl,M_one,M_two]
  have := M_three.2
  omega

theorem shift_optimal (c : ℕ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → 4 ≤ a+b →
      (maximum a + c) * (maximum b + c) ≤ maximum (a+b) + c) :
    c ≤ 1 := by
  have hs := h 1 3 (by decide) (by decide) (by decide)
  rw [M_one,show 1+3 = 4 by rfl] at hs
  have hu := M_four.2
  have hl := M_three.1
  by_contra! hbig
  have hprod : 4 * (15+c) ≤ (2+c) * (maximum 3+c) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end StateMaximum
