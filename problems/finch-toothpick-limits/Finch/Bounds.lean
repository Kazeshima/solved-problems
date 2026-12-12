import Finch.Lower
import Finch.Limits

namespace Finch

noncomputable section

open Filter Topology

variable {m l p k : ℕ}

theorem lower (h : cut m l k 1 1 3 = true) (hl : 0 < l) :
    (m:ℝ)/l ≤ liminf (scaled T) atTop := by
  rw [T_liminf,mul_comm,←div_le_iff₀ (by norm_num : (0:ℝ) < 2/3)]
  apply le_digitalMin
  intro n hn
  have hh : 3*(m:ℝ)*n^2 ≤ 2*l*A n := by exact_mod_cast global_lower h hn
  unfold scaled
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem upper (h : 0 < p ∧ p < 2^k ∧ 2*l*(sample k p).1 < 3*(m+1)*p^2)
    (hl : 0 < l) :
    liminf (scaled T) atTop < ((m:ℝ)+1)/l := by
  obtain ⟨hp,hk,hu⟩ := h
  rw [sample_eq hk] at hu
  have hh : 2*(l:ℝ)*A p < 3*(m+1)*p^2 := by exact_mod_cast hu
  rw [T_liminf]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (digitalMin_le hp) (by norm_num : (0:ℝ) ≤ 2/3))
  unfold scaled
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem interval_of_certificate {k' : ℕ} (h : cut m l k 1 1 3 = true)
    (hu : 0 < p ∧ p < 2^k' ∧ 2*l*(sample k' p).1 < 3*(m+1)*p^2)
    (hl : 0 < l) :
    liminf (scaled T) atTop ∈ Set.Ico ((m:ℝ)/l) (((m:ℝ)+1)/l) :=
  ⟨lower h hl, upper hu hl⟩

end
end Finch
