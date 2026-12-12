import Rhombus.Axis
import Rhombus.AxisAlgebra
import Rhombus.Half
import Rhombus.Square
import Rhombus.Formula

/-!
# First coronas up to isometry

Combining all eight symmetry contributions gives the full orbit count.
The nonsquare (4,1) gives 385, whereas the A233333 table lists 414.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

theorem axis_formula (n j : ℕ) (hj : 1 ≤ j) (hn : j < n) :
    axisSum n j = axis n j := by
  let P := (n+j)/2
  have he : 2^(j+1) * axisSum n j = numerator P j -
      (if (n+j)%2 = 0 then 1 else 0)*2^(j+1) := by
    unfold axisSum
    rw [mul_sum]
    calc
      _ = ∑ p ∈ cut P j, (plateau P j p.1 * plateau P j p.2 * boundary j p -
          if p.1+p.2-j = n then (2:ℚ)^(j+1) else 0) := by
        apply sum_congr rfl
        rintro ⟨a,b⟩ h
        simp only [mem_cut] at h
        exact scaled_product n j a b hj hn h.1.1.2 h.1.2.2 h.2
      _ = _ := by
        rw [sum_sub_distrib, sum_plateau P j hj (by unfold P; omega),
            ← sum_filter, sum_const, nsmul_eq_mul]
        unfold P
        rw [full_corner n j hj hn]
        split <;> simp
  unfold axis
  change _ = numerator P j / _ - _
  rw [eq_sub_iff_add_eq,eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]
  linarith

def smallValue (n k : ℕ) : ℚ := (total n k + half n k + axis n k + axis n (n-k))/4

theorem small_formula (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (smallOrbits n k : ℚ) = smallValue n k := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (small_burnside n k)
  push_cast at h
  rw [patch_count n k (by omega),half_count n k hk hn,axis_horizontal n k hk hn,
    axis_vertical n k hk hn,axis_formula n k hk (by omega),
    axis_formula n (n-k) (by omega) (by omega)] at h
  unfold smallValue
  linarith

theorem square_formula (k : ℕ) (hk : 1 ≤ k) :
    (squareOrbits k : ℚ) =
    (4*smallValue (2*k) k + (2*(k:ℚ)-1)*(2^k + 2*halfUnit (2*k))) / 8 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (square_burnside k)
  rw [inverse_count] at h
  push_cast at h
  rw [small_formula (2*k) k hk le_rfl,quarter_count k hk,
      edge_one_count,edge_three_count, Nat.cast_sub (by omega : 1 ≤ 2*k)] at h
  push_cast at h
  linarith

/-- Symmetry-reduced counts for every admissible pair in the A233332 model. -/
theorem orbit_formula (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (orbits n k : ℚ) = if n = 2*k then
      (4*smallValue n k + ((n:ℚ)-1)*(2^k + 2*halfUnit n)) / 8
    else smallValue n k := by
  unfold orbits
  split
  · subst n
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using square_formula k hk
  · exact small_formula n k hk hn

/-- The order-four nonsquare has 385 decorated orbits. -/
theorem four_one : orbits 4 1 = 385 := by
  have h := orbit_formula 4 1 (by decide) (by decide)
  rw [if_neg (by decide), smallValue, total_formula 4 1 (by decide) (by decide)] at h
  norm_num [mainTerm,W,tri,allPenalty,penalty,half,halfUnit,axis,numerator,D,E] at h
  exact_mod_cast h

end
end Rhombus.Corona
