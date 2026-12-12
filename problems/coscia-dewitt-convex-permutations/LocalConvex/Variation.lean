import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided variation count for continuous real sequences. -/
namespace LocalConvex
noncomputable section
open Filter Topology

/-- Either two adjacent entries have like strict signs or the outer
two entries have opposite strict signs. In particular a zero has
nonzero neighbours of opposite signs. -/
def Trio (x y z : ℝ) : Prop := 0 < x*y ∨ 0 < y*z ∨ x*z < 0

variable {x y z a b c : ℝ}

theorem Trio.shift (h : Trio x y z) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : 0 < b+c) : Trio (a*x-b*y-c*z) x y := by
  by_cases hp : 0 < x*y
  · exact .inr (.inl hp)
  have hn := not_lt.mp hp
  by_cases hx : x = 0
  · subst x
    have hy : 0 < y*z := by simpa [Trio] using h
    have hy' : 0 < y*y := mul_self_pos.mpr (left_ne_zero_of_mul hy.ne')
    have : 0 < b*(y*y) + c*(y*z) := by
      rcases lt_or_eq_of_le hb with hb | hb
      · exact add_pos_of_pos_of_nonneg (mul_pos hb hy') (mul_nonneg hc hy.le)
      · exact add_pos_of_nonneg_of_pos (by rw [← hb,zero_mul]) (mul_pos (by linarith) hy)
    exact .inr (.inr (by linarith))
  · have hx' := mul_self_pos.mpr hx
    have h' : x*z ≤ 0 := by
      rcases h with hp' | hy | hz
      · contradiction
      · by_contra ht
        have h₁ := mul_pos hx' hy
        have h₂ := mul_nonpos_of_nonpos_of_nonneg hn (le_of_not_ge ht)
        linarith
      · exact hz.le
    exact .inl (by linarith [mul_pos ha hx',mul_nonpos_of_nonneg_of_nonpos hb hn,
                             mul_nonpos_of_nonneg_of_nonpos hc h'])

theorem Trio.zero (h : Trio x 0 z) : x*z < 0 := by simpa [Trio] using h

/-- Count a downward crossing at the first nonpositive entry. -/
def step (x y : ℝ) : ℕ := if 0 < x ∧ y ≤ 0 then 1 else 0

def changes (u : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, step (u i) (u (i+1))

theorem changes_succ (u : ℕ → ℝ) (n : ℕ) :
    changes u (n+1) = changes u n + step (u n) (u (n+1)) := Finset.sum_range_succ _ _

theorem changes_mono (u : ℕ → ℝ) : Monotone (changes u) :=
  monotone_nat_of_le_succ (fun i => by rw [changes_succ]; omega)

theorem changes_large (u : ℕ → ℝ) {i j : ℕ} (h : i < j)
    (hi : 0 < u i) (hj : u j ≤ 0) : changes u i < changes u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [changes_succ]
    by_cases h' : 0 < u j
    · have hle := changes_mono u (show i ≤ j by omega)
      rw [step,if_pos ⟨h',hj⟩]
      omega
    · have hne : i ≠ j := by rintro rfl; contradiction
      have hh := ih (by omega) (not_lt.mp h')
      omega

theorem step_two (h : x*z < 0) (y : ℝ) :
    step x y + step y z = if 0 < x then 1 else 0 := by
  rcases mul_neg_iff.mp h with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · rcases le_or_gt y 0 with hy | hy
    · simp [step,hx,hy,not_lt.mpr hy]
    · simp [step,hx,hy,hz.le,not_le.mpr hy]
  · simp [step,not_lt.mpr hx.le,not_le.mpr hz]

end
end LocalConvex
