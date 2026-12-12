import ConvexPatterns.Limit
import ConvexPatterns.Lower

/-! A lower exponential rate. -/
namespace ConvexPatterns
open Filter Topology
noncomputable section

variable {k n h : ℕ} {t : ℝ}

def floorRate (h : ℕ) := (h.factorial:ℝ)^(((h+1:ℕ):ℝ)⁻¹)

theorem one_le_floor (h : ℕ) : 1 ≤ floorRate h :=
  Real.one_le_rpow (by exact_mod_cast (Nat.factorial_pos h)) (by positivity)

theorem floor_power (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (n : ℕ) :
    floorRate h ^ n ≤ (LocalConvex.count k n : ℝ) * h.factorial := by
  have hn : n ≤ (h+1)*(n/(h+1)+1) := by
    have := Nat.div_add_mod n (h+1)
    have := Nat.mod_lt n (show h+1 > 0 by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have he : floorRate h ^ (h+1) = h.factorial :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  apply le_trans (pow_le_pow_right₀ (one_le_floor h) hn)
  rw [pow_mul,he,pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower_bound hh hk n) (by positivity)

theorem eventual_floor (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (ht : t < floorRate h) :
    ∀ᶠ n : ℕ in atTop, t ≤ rootCount k n := by
  by_cases ht' : t ≤ 0
  · exact Eventually.of_forall (fun n => le_trans ht' (by unfold rootCount; positivity))
  have ht'' : 0 < t := by linarith
  have hp := ht''.trans ht
  have hf : 0 < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ t/floorRate h) ((div_lt_one hp).mpr ht)
  filter_upwards [ha.eventually (gt_mem_nhds (show (0:ℝ) < 1 / h.factorial by positivity)),
     eventually_ge_atTop (1:ℕ)] with n hn hn'
  change (t/floorRate h)^n < 1 / (h.factorial:ℝ) at hn
  rw [div_pow,div_lt_div_iff₀ (by positivity) hf,one_mul] at hn
  have hn'' : t^n ≤ (LocalConvex.count k n : ℝ) :=
    le_of_mul_le_mul_right (le_trans hn.le (floor_power hh hk n)) hf
  rw [← Real.pow_rpow_inv_natCast ht''.le (by omega : n ≠ 0)]
  exact Real.rpow_le_rpow (by positivity) hn'' (by positivity)

theorem liminf_bound (hh : 1 ≤ h) (hk : 2*h ≤ k+1) :
    floorRate h ≤ liminf (rootCount k) atTop :=
  (le_liminf_iff' (root_upper_bdd (by omega : k ≥ 1)).isCoboundedUnder_ge
    (root_lower_bdd k)).mpr (fun _ ht => eventual_floor hh hk ht)

end
end ConvexPatterns
