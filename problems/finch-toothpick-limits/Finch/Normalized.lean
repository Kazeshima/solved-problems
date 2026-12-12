import Finch.Modulus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Finch

noncomputable section

open Filter Topology

def scaled (f : ℕ → ℕ) (n : ℕ) := (f n : ℝ) / (n:ℝ)^2

def values := scaled A '' Set.Ici 1

/-- All positive integer samples are repeated at arbitrarily large arguments. -/
def digitalMin := sInf values

theorem self_similar (r n : ℕ) : scaled A (2^r*n) = scaled A n := by
  unfold scaled
  rw [A_scale]
  push_cast
  rw [mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
  norm_num
  exact mul_div_mul_left _ _ (by positivity)

theorem scale_bounds {n : ℕ} (hn : 0 < n) :
    4^(Nat.log 2 n) ≤ n^2 ∧ n^2 ≤ 4^(Nat.log 2 n+1) := by
  have hl := Nat.pow_log_le_self 2 hn.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hr : ∀ i : ℕ, (2^i)^2 = (4:ℕ)^i := by
    intro i
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  constructor
  · rw [← hr]
    exact Nat.pow_le_pow_left hl _
  · rw [← hr]
    exact Nat.pow_le_pow_left hu.le _

theorem A_bounds {n : ℕ} (hn : 0 < n) : n^2 ≤ 4*A n ∧ A n ≤ 4*n^2 := by
  have hl := A_mono (Nat.pow_log_le_self 2 hn.ne')
  have hu := A_mono (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  rw [A_pow] at hl
  rw [A_pow,Nat.succ_eq_add_one,pow_succ'] at hu
  obtain ⟨hl',hu'⟩ := scale_bounds hn
  rw [pow_succ' 4] at hu'
  omega

theorem scaled_bounds {n : ℕ} (hn : 0 < n) :
    1/4 ≤ scaled A n ∧ scaled A n ≤ 4 := by
  obtain ⟨hl,hu⟩ := A_bounds hn
  unfold scaled
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have he : (n:ℝ)^2 ≤ 4*A n := by exact_mod_cast hl
  constructor
  · linarith
  · exact_mod_cast hu

theorem values_nonempty : values.Nonempty := ⟨_,1,Set.left_mem_Ici,rfl⟩

theorem digitalMin_lower : (1:ℝ)/4 ≤ digitalMin := by
  apply le_csInf values_nonempty
  rintro _ ⟨n,hn,rfl⟩
  exact (scaled_bounds hn).1

theorem digitalMin_le {n : ℕ} (hn : 0 < n) : digitalMin ≤ scaled A n := by
  refine csInf_le ⟨(1:ℝ)/4,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨m,hm,rfl⟩
  exact (scaled_bounds hm).1

theorem le_digitalMin {c : ℝ} (h : ∀ n : ℕ, 0 < n → c ≤ scaled A n) : c ≤ digitalMin := by
  apply le_csInf values_nonempty
  rintro _ ⟨n,hn,rfl⟩
  exact h n hn

end
end Finch
