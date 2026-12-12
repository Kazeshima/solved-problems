import Mathlib.Tactic.NormNum
import Dyadic.Core

/-!
The induction data at stage 2k and the three copies used up to stage 4k+1.
Coordinates on the axes are already determined by Core.
-/

namespace Sieve

structure Base (k : ℤ) : Prop where
  pos : 0 < k
  parity : k = 1 ∨ k%2 = 0
  still : ∀ {x y : ℤ}, 0 < x → 0 < y →
    (C (2*k+1) x y ↔ C (2*k) x y ∨ x = k ∧ y = k)
  top : ∀ {x : ℤ}, 0 ≤ x → x < k → (C (2*k) x k ↔ (x+k)%2 = 1)
  side : ∀ {y : ℤ}, 0 ≤ y → y < k → (C (2*k) (k-1) y ↔ (k-1+y)%2 = 0)
  shift : ∀ {j t : ℤ}, 0 ≤ j → j ≤ 2*k → 0 < t → t%2 = 1 →
    (C j t 1 ↔ C (j+1) 1 (t+1))

structure Split (k j : ℤ) : Prop where
  old : ∀ {x y : ℤ}, 0 < x → x < k → 0 < y → y ≤ k →
    (C (2*k+j) x y ↔ C (2*k) x y)
  high : ∀ {x y : ℤ}, 0 < x → k < y →
    (C (2*k+j) x y ↔ C j (x-k) (y-k))
  belt : ∀ {x : ℤ}, k ≤ x → (C (2*k+j) x k ↔ C j (x-k) 0)
  low : ∀ {x y : ℤ}, k ≤ x → 0 < y → y < k →
    (C (2*k+j) x y ↔ C (j+1) (k-y) (x-k+1))

variable {k j x y : ℤ}

theorem first : Base 1 := by
  constructor
  · omega
  · omega
  · intro x y hx hy
    constructor
    · intro h
      have := bounds h
      exact .inr (by omega)
    · rintro (h | ⟨rfl,rfl⟩)
      · exact persists (by omega) h
      · unfold C
        rw [Toothpick.diag]
        omega
  · intro x hx h
    have hz : x = 0 := by omega
    subst x
    rw [axisY _ (by omega)]
    omega
  · intro y hy h
    have hz : y = 0 := by omega
    subst y
    rw [show (1:ℤ)-1 = 0 by omega, origin]
    omega
  · intro j t hj hh ht _
    apply iff_of_false <;> intro h <;> have := bounds h <;> omega

theorem split_start (b : Base k) : Split k 0 := by
  have hk := b.pos
  constructor
  · intros
    rw [add_zero]
  · intro x y hx hy
    apply iff_of_false
    · intro h
      have := bounds h
      omega
    · exact zero_time _ _
  · intro x hx
    apply iff_of_false
    · intro h
      have := bounds h
      omega
    · exact zero_time _ _
  · intro x y hx hy h
    apply iff_of_false <;> intro ht <;> have := bounds ht <;> omega

theorem Base.old_still (b : Base k) (hx : 0 < x) (hxl : x < k) (hy : 0 < y) :
    C (2*k+1) x y ↔ C (2*k) x y := by
  rw [b.still hx hy, or_iff_left (by omega)]

theorem Base.side_signed (b : Base k) (hx : -k < x) (hxl : x < k) :
    C (2*k) x k ↔ (x+k)%2 = 1 := by
  by_cases ha : 0 ≤ x
  · exact b.top ha hxl
  · rw [← symmX, b.top (by omega) (by omega)]
    omega

theorem Split.belt_iff (s : Split k j) (hx : k ≤ x) :
    C (2*k+j) x k ↔ x = k ∧ 1 ≤ j := by
  rw [s.belt hx]
  by_cases he : x = k
  · subst x
    rw [sub_self, origin]
    omega
  · exact iff_of_false (axisX j (by omega)) (by omega)

end Sieve
