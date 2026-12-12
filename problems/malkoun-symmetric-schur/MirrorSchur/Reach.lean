import MirrorSchur.Triples
import MirrorSchur.PairLimit

/-! Two sizes suffice to approach the optimal constant in every higher order. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem plus_two {m : ℕ} (h : approaches m (-(K^m))) : approaches (m+2) (K^(m+2)) := by
  simpa only [pow_add, neg_mul_neg] using h.mul Two.negative

theorem minus_two {m : ℕ} (h : approaches m (K^m)) : approaches (m+2) (-(K^(m+2))) := by
  simpa only [pow_add, mul_neg] using h.mul Two.negative

theorem both (h : n = 3 ∨ 5 ≤ n) : approaches n (K^n) ∧ approaches n (-(K^n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 3
    · subst n
      exact ⟨Three.positive, Three.negative⟩
    by_cases hn6 : n = 6
    · subst n
      constructor
      · simpa only [← pow_add] using Three.positive.mul Three.positive
      · simpa only [mul_neg, ← pow_add] using Three.positive.mul Three.negative
    have e : n = (n-2) + 2 := by omega
    obtain ⟨hp,hm⟩ := ih (n-2) (by omega) (by omega)
    rw [e]
    exact ⟨plus_two hm, minus_two hp⟩

theorem reach (h : 3 ≤ n) : approaches n (K^n) := by
  by_cases h4 : n = 4
  · subst n
    exact plus_two Two.negative
  exact (both (by omega)).1

end
end MirrorSchur
