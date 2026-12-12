import LocalConvex.Quotient
import LocalConvex.Variation

/-! The two denominator functions as the zeroth terms of sequences. -/
namespace LocalConvex
noncomputable section
open Filter Topology

def row (k : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => Δ k q
  | i+1 => P k (i+1) q

variable {k i : ℕ} {q : ℝ}

theorem row_analytic (hq : |q| < 1) (k i : ℕ) :
    AnalyticAt ℝ (fun x => row k x i) q := by
  cases i with
  | zero => exact Δ_analytic hq k
  | succ i => exact P_analytic hq k (i+1)

theorem row_eq (k : ℕ) (q : ℝ) {i : ℕ} (hi : 1 ≤ i) : row k q i = P k i q := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem row_rec (hq : |q| < 1) (k : ℕ) (hi : 1 ≤ i) :
    row k q i = row k q (i+1) - q^(i+k+2)*row k q (i+k+1) := by
  rw [row_eq _ _ hi,row,row,P_rec hq]

theorem row_shift (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 < q) (h : q < 1)
    (i : ℕ) (ht : Trio (row k q (i+1)) (row k q (i+2)) (row k q (i+3))) :
    Trio (row k q i) (row k q (i+1)) (row k q (i+2)) := by
  have ha : |q| < 1 := by rw [abs_of_pos hq]; exact h
  have hc : 0 < 1-q := by linarith
  by_cases hi : i = 0
  · subst i
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · simpa [row,Δ] using ht.shift hc (pow_pos hq 3).le (le_refl 0) (by positivity)
    · simpa [row,Δ] using ht.shift hc (pow_pos hq 2).le (pow_pos hq 4).le (by positivity)
  · rw [row_rec ha k (by omega : 1 ≤ i)]
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · simpa only [one_mul,zero_mul,sub_zero] using
        ht.shift one_pos (pow_pos hq (i+1+2)).le (le_refl 0) (by positivity)
    · simpa only [one_mul,zero_mul,sub_zero] using
        ht.shift one_pos (le_refl 0) (pow_pos hq (i+2+2)).le (by positivity)

theorem row_tail (hr : 0 ≤ q) (hr' : q < 1) (k : ℕ) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ z : ℝ, |z| ≤ q → 0 < row k z i := by
  obtain ⟨n,hn⟩ := positive_tail hr hr' k
  refine ⟨n+1,fun i hi z hz => ?_⟩
  rw [row_eq k z (by omega : 1 ≤ i)]
  exact hn i (by omega) z hz

theorem row_trio (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 < q) (h : q < 1)
    (i : ℕ) : Trio (row k q i) (row k q (i+1)) (row k q (i+2)) := by
  obtain ⟨n,hn⟩ := row_tail hq.le h k
  have claim : ∀ d j : ℕ, n ≤ j+d →
      Trio (row k q j) (row k q (j+1)) (row k q (j+2)) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hh := (abs_of_pos hq).le
      exact .inl (mul_pos (hn j hj q hh) (hn (j+1) (by omega) q hh))
    | succ d ih =>
      intro j hj
      exact row_shift hk hk' hq h j (ih (j+1) (by omega))
  exact claim n i (by omega)

end
end LocalConvex
