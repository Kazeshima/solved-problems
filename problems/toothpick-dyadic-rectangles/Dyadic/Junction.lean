import Dyadic.Lower

/-!
The seam between the translated and rotated copies. A one-step
identity prevents the copies from creating unwanted horizontal sticks.
-/

namespace Sieve

open Toothpick

variable {k j x : ℤ}

theorem Split.junction (s : Split k j) (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k)
    (hx : k ≤ x) (ho : (x+k)%2 = 1) :
    C (2*k+j) x (k-1) ↔ C (2*k+j) x (k+1) := by
  have hk := b.pos
  rw [s.lower_y b hmax hx (by omega) (by omega) (by omega),
      s.high (by omega) (by omega), show k-(k-1) = 1 by omega, show k+1-k = 1 by omega]
  exact (b.shift hj hmax (by omega) (by omega)).symm

theorem Split.advance_belt (s : Split k j) (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k)
    (hx : k ≤ x) :
    C (2*k+(j+1)) x k ↔ C (j+1) (x-k) 0 := by
  have hk := b.pos
  by_cases hw : x = k
  · subst x
    rw [sub_self, origin]
    apply iff_of_true _ (by omega)
    exact persists (n := 2*k+1) (by omega) ((b.still hk hk).mpr (.inr ⟨rfl, rfl⟩))
  · apply iff_of_false _ (axisX _ (by omega))
    rw [show 2*k+(j+1) = 2*k+j+1 by omega]
    by_cases he : (x+k)%2 = 0
    · rw [vertical (by omega) he, s.belt_iff hx, s.belt_iff (x := x-1) (by omega),
          s.belt_iff (x := x+1) (by omega), Toothpick.One]
      omega
    · have ho : (x+k)%2 = 1 := by omega
      rw [horizontal (by omega) ho, s.junction b hj hmax hx ho, s.belt_iff hx, one_self]
      simp [hw]

theorem split_step (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k) (s : Split k j) :
    Split k (j+1) :=
  ⟨s.advance_old b hj, s.advance_high b hj hmax, s.advance_belt b hj hmax,
   s.advance_low b hj hmax⟩

theorem Base.split (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k+1) : Split k j := by
  have aux : ∀ i : ℕ, (i : ℤ) ≤ 2*k+1 → Split k i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact split_start b
    | succ i ih =>
      intro hi
      rw [Int.natCast_succ]
      exact split_step b (by omega) (by omega) (ih (by omega))
  have hs := aux j.toNat (by omega)
  rwa [Int.toNat_of_nonneg hj] at hs

end Sieve
