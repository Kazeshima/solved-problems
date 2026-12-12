import Finch.Uniform

namespace Finch

noncomputable section

def peakUpTo : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peakUpTo n) (B (n+1)-A (n+1))

/-- The maximum discrepancy of the two integer profiles on [0,2^r]. -/
def peak (r : ℕ) := peakUpTo (2^r)

theorem peak_spec (r : ℕ) :
    (∃ n ≤ 2^r, peak r = B n-A n) ∧
    ∀ n ≤ 2^r, B n-A n ≤ peak r := by
  unfold peak
  generalize 2^r = m
  induction m with
  | zero =>
    refine ⟨⟨0,le_rfl,by simp [peakUpTo]⟩,?_⟩
    intro n hn
    simp [show n = 0 by omega,peakUpTo]
  | succ m ih =>
    rw [peakUpTo]
    obtain ⟨⟨n,hn,he⟩,hu⟩ := ih
    constructor
    · rcases le_total (peakUpTo m) (B (m+1)-A (m+1)) with hh | hh
      · exact ⟨m+1,le_rfl,max_eq_right hh⟩
      · exact ⟨n,by omega,(max_eq_left hh).trans he⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | hl
      · exact le_max_right _ _
      · exact le_trans (hu i (by omega)) (le_max_left _ _)

theorem peak_estimate {r s t h : ℕ} (hs : s ≤ r) (ht : t < 2^s) (hh : 0 < h) :
    (tail A r t:ℝ) - tail A r h*(1+spread (r-s) t/(h:ℝ)^2) ≤ peak r ∧
    (peak r:ℝ) ≤ tail A r t + tail A r h*(1+spread r t/(h:ℝ)^2) := by
  obtain ⟨⟨n,hn,he⟩,hu⟩ := peak_spec r
  constructor
  · have hh' : (B (2^r-t):ℝ) - A (2^r-t) ≤ peak r := by
      rw [←Nat.cast_sub (A_le_B _)]
      exact_mod_cast hu _ (Nat.sub_le _ _)
    exact (uniform_lower hs ht hh).trans hh'
  · rw [he,Nat.cast_sub (A_le_B _)]
    exact uniform_upper hn t hh

end
end Finch
