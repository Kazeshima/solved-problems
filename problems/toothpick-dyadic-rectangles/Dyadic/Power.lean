import Dyadic.Side
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum

namespace Sieve

/-- Positive integral powers of two, including one. -/
def Power (p : ℤ) := ∃ i : ℕ, p = 2^i

variable {k p q : ℤ}

theorem power (i : ℕ) : Power (2^i) := ⟨i, rfl⟩

theorem Power.base (h : Power k) : Base k := by
  obtain ⟨m,rfl⟩ := h
  exact dyadic m

theorem Power.pos (h : Power k) : 0 < k := h.base.pos

theorem Power.mul (h : Power p) (g : Power q) : Power (p*q) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j, (pow_add _ _ _).symm⟩

theorem Power.double (h : Power p) : Power (2*p) := (power 1).mul h

theorem Power.spacing (h : Power p) (g : Power q) (hl : p < q) : 2*p ≤ q := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  have he : i < j := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp hl
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show i+1 ≤ j by omega)
  rw [pow_succ] at hh
  omega

theorem Power.exclude (h : Power p) (hl : p < q) (hu : q < 2*p) : ¬Power q := by
  intro g
  have := h.spacing g hl
  omega

theorem Power.last_iff (h : Power p) (hl : p < q) (hu : q ≤ 2*p) :
    Power q ↔ q = 2*p := by
  constructor
  · intro g
    have := h.spacing g hl
    omega
  · rintro rfl
    exact h.double

theorem choose_segment (m : ℕ) {r : ℤ} (hr : 1 ≤ r) (hs : r < 2^m) :
    ∃ i : ℕ, i < m ∧ 2^i ≤ r ∧ r < 2*(2^i) := by
  induction m with
  | zero =>
    rw [pow_zero] at hs
    omega
  | succ m ih =>
    rw [pow_succ] at hs
    by_cases h : r < 2^m
    · obtain ⟨i,hi,a,b⟩ := ih h
      exact ⟨i, by omega, a, b⟩
    · exact ⟨m, by omega, by omega, by omega⟩

theorem scale_bound {i m : ℕ} (h : i < m) : (2:ℤ)*2^i ≤ 2^m := by
  have hl := pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) h
  exact (power i).spacing (power m) hl

end Sieve
