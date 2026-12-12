import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-!
# An integral quadratic form with no nonzero zero

For t > 2, the equation m² + n² = t m n has no positive solution.
Replacing the larger entry by its conjugate root decreases the sum.
-/

namespace Hughes.Separation
variable {t m n : Int}

private theorem decrease (ht : 2 < t) (hm : 0 < m) (hn : 0 < n) (hle : n ≤ m)
    (he : m*m+n*n=t*m*n) :
    ∃ k : Int, 0 < k ∧ k < m ∧ n*n+k*k=t*n*k := by
  have hh : m*(t*n-m) = n*n := by
    calc
      _ = t*m*n - m*m := by ring
      _ = n*n := by omega
  have hk : 0 < t*n-m := by
    by_contra h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m)
      (by omega : t*n-m≤0)
    have := Int.mul_pos hn hn
    omega
  have hl : t*n-m < m := by
    by_cases h : n=m
    · subst n
      have := Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right ht hm) hm
      rw [Int.mul_assoc 2] at this
      omega
    by_contra h'
    have h₁ := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ t*n-m) (by omega : 0≤m)
    have h₂ := Int.mul_lt_mul_of_pos_left (by omega : n<m) hn
    have h₃ := Int.mul_lt_mul_of_pos_right (by omega : n<m) hm
    omega
  refine ⟨_,hk,hl,?_⟩
  rw [←hh]
  ring

private theorem positive_impossible (ht : 2 < t) (hm : 0 < m) (hn : 0 < n)
    (he : m*m+n*n=t*m*n) : False := by
  generalize hs : (m+n).toNat = s
  induction s using Nat.strong_induction_on generalizing m n with
  | h s ih =>
    rcases le_total n m with hm'|hn'
    · obtain ⟨k,hk,hk',eq⟩ := decrease ht hm hn hm' he
      exact ih (n+k).toNat (by omega) hn hk eq rfl
    · have he' : n*n+m*m=t*n*m := by rw [Int.add_comm,he]; ring
      obtain ⟨k,hk,hk',eq⟩ := decrease ht hn hm hn' he'
      exact ih (m+k).toNat (by omega) hm hk eq rfl

theorem integral_zero (ht : 2 < t) (he : m*m+n*n=t*m*n) : m=0 := by
  by_contra hm
  have hpos : 0 < m*m+n*n := by
    have hh : 0 < m*m := mul_self_pos.mpr hm
    have := mul_self_nonneg n
    omega
  rw [he,Int.mul_assoc] at hpos
  have hh : 0 < m*n := by
    apply Classical.byContradiction
    intro h
    exact (not_le_of_gt hpos) (Int.mul_nonpos_of_nonneg_of_nonpos
      (by omega : 0≤t) (le_of_not_gt h))
  rcases mul_pos_iff.mp hh with ⟨hm,hn⟩|⟨hm,hn⟩
  · exact positive_impossible ht hm hn he
  · apply positive_impossible ht (show 0 < -m by omega) (show 0 < -n by omega)
    simpa using he

end Hughes.Separation
