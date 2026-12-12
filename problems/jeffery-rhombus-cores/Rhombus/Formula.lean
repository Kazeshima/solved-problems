import Rhombus.Unrestricted
import Rhombus.Long
import Rhombus.Expansion

/-!
# The closed formula and congruence for Jeffery's first coronas

The two polynomial terms have degrees four and five in the row index n.
The remaining linear term comes from a pair of exactly opposite long sectors.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def allPenalty (n k : ℚ) : ℚ := penalty k (n-k) + penalty (n-k) k

/-- Closed form of the coefficient sum defining A233332, for every admissible pair. -/
theorem total_formula (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    total n k = (4:ℚ)^n * (mainTerm n k ((n:ℚ)-k) / 16)
      - (2:ℚ)^n * (allPenalty n k / 8) + ((n:ℚ)-2) := by
  let u := n - k
  have he : n = k + u := by unfold u; omega
  have hu : 1 ≤ u := by unfold u; omega
  have hu' : (u : ℚ) = (n:ℚ)-k := Nat.cast_sub (by omega)
  have h := expanded n k u he
  rw [sum_noneLong n k u he hk hu, sum_oneLong n k u he hk hu,
      sum_oneLong n u k (by omega) hu hk, sum_twoLong n k u he hk hu,
      sum_twoLong n u k (by omega) hu hk, hu'] at h
  have hp : ((2 : ℚ)^n)^2 = 4^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [hp] at h
  unfold allPenalty
  linarith

private def Whole (q : ℚ) : Prop := ∃ z : ℤ, q = z

private theorem Whole.mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by push_cast; rfl⟩

private theorem whole_sum {α : Type} (s : Finset α) (f : α → ℚ) (hf : ∀ a, Whole (f a)) :
    Whole (∑ a ∈ s, f a) := by
  choose z hz using hf
  exact ⟨∑ a ∈ s, z a, by simp only [hz, Int.cast_sum]⟩

private theorem whole_w (g : ℕ) : Whole (w g) := by
  unfold w
  split
  · exact ⟨2,by norm_num⟩
  · exact ⟨1,by norm_num⟩

private theorem whole_base (t x y : ℕ) : Whole (base t x y) := by
  unfold base
  split
  · exact whole_w _
  · exact ⟨0,by norm_num⟩

private theorem whole_correction (n g : ℕ) : Whole (correction n g) := by
  unfold correction
  split
  · exact ⟨((g-n : ℕ) : ℤ)+2,by push_cast; rfl⟩
  · exact ⟨0,by norm_num⟩

private theorem whole_main (n t u : ℕ) (he : n = t+u) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    Whole (mainTerm n t u) := by
  rw [← sum_noneLong n t u he ht hu]
  apply whole_sum
  intro p
  exact (((whole_base _ _ _).mul (whole_base _ _ _)).mul
    (whole_base _ _ _)).mul (whole_base _ _ _)

private theorem whole_penalty (n t u : ℕ) (he : n = t+u) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    Whole (penalty t u) := by
  rw [← sum_oneLong n t u he ht hu]
  apply whole_sum
  intro p
  exact (((whole_correction _ _).mul (whole_w _)).mul (whole_w _)).mul (whole_w _)

/-- Jeffery's A233332 congruence, expressed as an integer witness in the rational model. -/
theorem congruence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) (h3 : 3 ≤ n) :
    ∃ z : ℤ, total n k = (n:ℚ)-2 + (2:ℚ)^(n-3) * z := by
  let u := n - k
  have he : n = k + u := by unfold u; omega
  have hu : 1 ≤ u := by unfold u; omega
  have hu' : (u : ℚ) = (n:ℚ)-k := Nat.cast_sub (by omega)
  obtain ⟨a,ha⟩ := whole_main n k u he hk hu
  obtain ⟨b,hb⟩ := whole_penalty n k u he hk hu
  obtain ⟨c,hc⟩ := whole_penalty n u k (by omega) hu hk
  refine ⟨2^(n-1)*a-b-c, ?_⟩
  rw [total_formula n k hk hn, allPenalty, ← hu', ha, hb, hc]
  have h4 : (4:ℚ)^n = 16*2^(n-3)*2^(n-1) := by
    rw [show (16:ℚ) = 2^4 by norm_num, ← pow_add, ← pow_add,
        show 4+(n-3)+(n-1) = 2*n by omega, pow_mul]
    norm_num
  have h2 : (2:ℚ)^n = 8*2^(n-3) := by
    rw [show (8:ℚ) = 2^3 by norm_num, ← pow_add, show 3+(n-3) = n by omega]
  rw [h4,h2]
  push_cast
  ring

end
end Rhombus.Corona
