import ConvexPatterns.Central
import ConvexPatterns.Subexp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite upper exponential rate for every positive k. This bound
does not identify the limit. -/
namespace ConvexPatterns
open Filter Topology
noncomputable section

variable {k n : ℕ} {t : ℝ}

def rootCount (k n : ℕ) := (LocalConvex.count k n : ℝ)^((n:ℝ)⁻¹)

def ceilingRate (k : ℕ) : ℝ := ((k:ℝ)+1)^(k+1)/(k:ℝ)^k

theorem ceiling_pos (hk : k ≥ 1) : 0 < ceilingRate k := by
  have : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold ceilingRate
  positivity

theorem eventual_count (hk : k ≥ 1) (ht : ceilingRate k < t) :
    ∀ᶠ n : ℕ in atTop, (LocalConvex.count k n : ℝ) ≤ t^n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh := ceiling_pos hk
  have hx : 1 < t / ceilingRate k := (one_lt_div hh).mpr ht
  filter_upwards [subexponential hx,eventually_ge_atTop (9:ℕ)] with n hn hn'
  have hu : (LocalConvex.count k n : ℝ) * ((k:ℝ)^k)^n ≤
      (n:ℝ)^(2*n.sqrt+1) * (((k:ℝ)+1)^(k+1))^n := by
    exact_mod_cast central_bound hk hn'
  calc
    _ ≤ (n:ℝ)^(2*n.sqrt+1) * (ceilingRate k)^n := by
      rw [ceilingRate,div_pow,← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr hu
    _ ≤ (t / ceilingRate k)^n * (ceilingRate k)^n := by
      exact mul_le_mul_of_nonneg_right hn (pow_nonneg hh.le _)
    _ = _ := by rw [← mul_pow,div_mul_cancel₀ _ hh.ne']

theorem eventual_root (hk : k ≥ 1) (ht : ceilingRate k < t) :
    ∀ᶠ n : ℕ in atTop, rootCount k n ≤ t := by
  have ht' := (ceiling_pos hk).trans ht
  filter_upwards [eventual_count hk ht,eventually_ge_atTop (1:ℕ)] with n hn hn'
  apply le_trans (Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ (n:ℝ)⁻¹))
  exact (Real.pow_rpow_inv_natCast ht'.le (by omega : n ≠ 0)).le

theorem root_lower_bdd (k : ℕ) : IsBoundedUnder (· ≥ ·) atTop (rootCount k) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (fun n => by
    change 0 ≤ rootCount k n
    unfold rootCount
    positivity))⟩

theorem root_upper_bdd (hk : k ≥ 1) : IsBoundedUnder (· ≤ ·) atTop (rootCount k) :=
  ⟨ceilingRate k + 1, eventually_map.mpr (eventual_root hk (by linarith))⟩

theorem limsup_bound (hk : k ≥ 1) : limsup (rootCount k) atTop ≤ ceilingRate k :=
  (limsup_le_iff' (root_lower_bdd k).isCoboundedUnder_le (root_upper_bdd hk)).mpr
    (fun _ ht => eventual_root hk ht)

end
end ConvexPatterns
