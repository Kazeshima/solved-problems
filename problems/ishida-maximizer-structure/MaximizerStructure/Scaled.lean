import MaximizerStructure.Payout
import MaximizerStructure.Consequences

/-!
The product bound with a larger reward per state. It implies a
rational shift of 51/40 whenever one factor has size at least four.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum
variable {n a b : ℕ}

theorem M_large (h : 4 ≤ n) : 52 ≤ maximum n := by
  induction n, h using Nat.le_induction with
  | base => exact M_four.1
  | succ n h ih =>
    have hprod := product_strict (a := n) (b := 1) (by omega) (by decide)
    rw [M_one] at hprod
    omega

theorem payout_max {I : Market n} {T : History n} {f : Event n}
    (ht : I.Terminal T) (hf : Sole T f) (h : I.states.card = maximum n) :
    ∃ L : List (Agent n), L.Nodup ∧ (∀ t ∈ L, t ≠ f.2) ∧
      scaledFloor n I.states.card ≤ 16 * reward I.states L := by
  apply (optimal_protected h ht).payout ht hf
  · intro hn
    rw [h,hn]
    exact M_three.1
  · intro hn
    rw [h]
    exact (by decide : 32 ≤ 52).trans (M_large hn)

def bonus (n : ℕ) := scaledFloor n (maximum n)

theorem product_scaled (ha : 0 < a) (hb : 0 < b) :
    16 * (maximum a * maximum b) + bonus a + bonus b + 16 ≤ 16 * maximum (a+b) := by
  obtain ⟨A,hA⟩ := maximum_attained a
  obtain ⟨B,hB⟩ := maximum_attained b
  obtain ⟨X,hx⟩ := A.terminal_exists
  obtain ⟨Y,hy⟩ := B.terminal_exists
  obtain ⟨f,hf⟩ := hx.sole_exists ha
  obtain ⟨g,hg⟩ := hy.sole_exists hb
  obtain ⟨L,hl,hlf,hlb⟩ := payout_max hx hf hA
  obtain ⟨R,hr,hrg,hrb⟩ := payout_max hy hg hB
  obtain ⟨K,hk⟩ := (Gluing.pieces A B).boost hx hy hf hg L R hl hr hlf hrg
  have hh := hk.trans (le_maximum _)
  rw [hA] at hlb
  rw [hB] at hrb
  rw [hA,hB] at hh
  unfold bonus
  omega

theorem bonus_big (hn : 4 ≤ n) :
    2040 * maximum n + 3120 ≤ 100 * bonus n := by
  have := M_large hn
  rw [bonus,scaledFloor,if_neg (by omega : ¬n ≤ 2),if_neg (by omega : n ≠ 3)]
  omega

theorem bonus_uniform (hn : 0 < n) :
    2040 * maximum n ≤ 100 * bonus n + 4080 := by
  by_cases h : 4 ≤ n
  · have := bonus_big h
    omega
  have hor : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hor with rfl | rfl | rfl
  · norm_num [bonus,scaledFloor,floorReward,M_one]
  · norm_num [bonus,scaledFloor,floorReward,M_two]
  · have := M_three.2
    norm_num [bonus,scaledFloor]
    omega

/-- After multiplying through by 1600, the shift is 51/40. -/
theorem rational_large (ha : 0 < a) (hb : 0 < b) (h : 4 ≤ a ∨ 4 ≤ b) :
    1600 * (maximum a * maximum b) + 2040 * (maximum a + maximum b) + 561 ≤
      1600 * maximum (a+b) := by
  have := product_scaled ha hb
  rcases h with h | h
  · have := bonus_big h
    have := bonus_uniform hb
    omega
  · have := bonus_big h
    have := bonus_uniform ha
    omega

end StateMaximum
