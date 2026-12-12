import Finch.Maximum

namespace Finch

noncomputable section

open Filter Topology

theorem step_down {n : ℕ} (hn : 0 < n) :
    scaled A n ≤ scaled A (n+1)+2/(n:ℝ) := by
  have he : (A n:ℝ)*(n+1)^2 ≤ (A (n+1):ℝ)*n^2+2*n*(n+1)^2 := by
    have hu : (A n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast A_upper n
    have hm : (A n:ℝ) ≤ (A (n+1):ℝ) := by exact_mod_cast (A_mono (Nat.le_succ n))
    have hp : (0:ℝ) ≤ n := by positivity
    have h₁ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(n:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_right hm (sq_nonneg (n:ℝ))
    linarith [show (0:ℝ) ≤ (n:ℝ)^2 by positivity]
  unfold scaled
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ))]

theorem dyadic_one (k : ℕ) : scaled A (2^k) = 1 := by
  simpa [scaled] using self_similar k 1

theorem dense {x ε : ℝ} (hx : x ∈ Set.Icc digitalMin 1) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ |scaled A n-x| < ε := by
  classical
  obtain ⟨m,hm,hu⟩ : ∃ m : ℕ, 0 < m ∧ scaled A m < x+ε := by
    by_contra! h
    linarith [hx.1,le_digitalMin h]
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  let N := 2^k
  have hk' : (k:ℝ) < N := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hN : 0 < N := by unfold N; positivity
  have hs : ∃ n : ℕ, N ≤ n ∧ scaled A n < x+ε := by
    exact ⟨N*m,Nat.le_mul_of_pos_right _ hm,by rw [self_similar]; exact hu⟩
  let j := Nat.find hs
  obtain ⟨hj,hj'⟩ := Nat.find_spec hs
  change N ≤ j at hj
  change scaled A j < x+ε at hj'
  refine ⟨j,by omega,abs_lt.mpr ⟨?_,by linarith⟩⟩
  rcases hj.eq_or_lt with hh | hh
  · rw [←hh,dyadic_one]
    linarith [hx.2]
  · have hl : x+ε ≤ scaled A (j-1) := by
      by_contra! h
      exact Nat.find_min hs (by change j-1 < j; omega) ⟨by omega,h⟩
    have hp : 0 < j-1 := by omega
    have hd := step_down hp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hd
    have ht : 2/(↑(j-1):ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity),mul_comm,←div_lt_iff₀ he]
      exact lt_of_lt_of_le (hk.trans hk') (by exact_mod_cast (show N ≤ j-1 by omega))
    linarith

end
end Finch
