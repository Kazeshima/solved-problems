import Finch.Normalized

namespace Finch

noncomputable section

open Filter Topology

theorem scale_gap {n : ℕ} (hn : 0 < n) :
    0 ≤ scaled B n - scaled A n ∧
    scaled B n - scaled A n ≤ 4*((3:ℝ)/4)^(Nat.log 2 n - Nat.log 2 n/2) := by
  let k := Nat.log 2 n
  let d := k - k/2
  let s := k/2+1
  have he : d+s = k+1 := by unfold d s; omega
  have hb : budget (fun _ => 1) (k+1) ≤ 2^s := by
    rw [budget_one]
    dsimp [s]
    rw [pow_succ']
    have := Nat.lt_two_pow_self (n := k/2)
    omega
  have hn' : n ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hh := (standard.modulus toothpick_drift hn' (by omega : s ≤ k+1) hb).1
  rw [show k+1-s = d by omega] at hh
  have hh' : (B n : ℝ) ≤ A n + (3:ℝ)^d * 4^s := by exact_mod_cast hh
  have hl : (4:ℝ)^k ≤ (n:ℝ)^2 := by exact_mod_cast (scale_bounds hn).1
  unfold scaled
  rw [←sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast A_le_B n)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (3:ℝ)^d * 4^s := by linarith
    _ = 4*((3:ℝ)/4)^d * 4^k := by
      rw [div_pow]
      field_simp
      rw [mul_assoc,←pow_add,Nat.add_comm,he,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem gap_limit :
    Tendsto (fun n => scaled B n - scaled A n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => Nat.log 2 n - Nat.log 2 n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    refine eventually_atTop.2 ⟨2^(2*b),fun n h => ?_⟩
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
    omega
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp h
  have hu := ht.const_mul (4:ℝ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact eventually_atTop.2 ⟨1,fun n h => (scale_gap h).1⟩
  · exact eventually_atTop.2 ⟨1,fun n h => (scale_gap h).2⟩

end
end Finch
