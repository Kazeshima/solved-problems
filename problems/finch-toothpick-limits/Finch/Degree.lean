import Finch.Incidence
import Mathlib.Tactic.IntervalCases

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G)

@[simp] theorem count_zero : L.count 0 = 0 := rfl
@[simp] theorem count_one : L.count 1 = 1 := Set.ncard_singleton _

theorem count_le (n : ℕ) : L.count n ≤ L.count (n+1) := by
  cases n
  · simp
  · exact Set.ncard_le_ncard L.step_extends (L.active_finite _)

theorem count_mono : Monotone L.count := monotone_nat_of_le_succ L.count_le

theorem doubling_size (n m : ℕ) :
    (scale (L.active n) ∪ L.mids (L.active m)).ncard =
      L.count (n+1) + (L.mids (L.active m)).ncard := by
  rw [Set.ncard_union_eq (L.scaled_disjoint _ _) ((L.active_finite n).image _)
    (((L.active_finite m).prod L.finite).image _),scale,
    Set.ncard_image_of_injective _ L.inject]
  rfl

theorem count_even {n : ℕ} (hn : 0 < n) :
    L.count (2*n) = L.count n * L.dirs.ncard + 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2*(i+1) = 2*i+1+1 by omega, count, (L.doubling i).1, L.doubling_size, add_comm]
  exact L.incidence i

theorem count_odd {n : ℕ} (hn : 0 < n) :
    L.count (2*n+1) + L.count n = L.count (n+1) + L.count n * L.dirs.ncard + 1 := by
  cases n with
  | zero => omega
  | succ i =>
    have he := L.incidence i
    change (L.mids (L.active i)).ncard + L.count (i+1) = L.count (i+1) * L.dirs.ncard + 1 at he
    rw [show 2*(i+1)+1 = 2*i+2+1 by omega, count, (L.doubling i).2, L.doubling_size,
      add_assoc, he, ← add_assoc]

theorem same_degree {H : Type} [AddCommGroup H] (M : Lattice H)
    (h : L.dirs.ncard = M.dirs.ncard) (n : ℕ) : L.count n = M.count n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₀ : n ≤ 1
    · interval_cases n <;> simp
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2*(n/2) by omega, L.count_even (by omega), M.count_even (by omega),
        ih (n/2) (by omega), h]
    · have h₁ := L.count_odd (n := n/2) (by omega)
      rw [ih (n/2) (by omega), ih (n/2+1) (by omega), h, ← M.count_odd (by omega)] at h₁
      rw [show n = 2*(n/2)+1 by omega]
      exact Nat.add_right_cancel h₁

end Finch.Lattice
