import LocalConvex.Ordinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Eliminating the boundary states to obtain a scalar recurrence. -/
namespace LocalConvex
noncomputable section
open Cap Filter Topology

def B (k i : ℕ) (q : ℝ) := T k (bound k) (bound (k+i)) (bound (k+1)) q

def total (k : ℕ) (q : ℝ) := T k (bound k) free (bound (k+1)) q

variable {k i : ℕ} {q : ℝ}

theorem T_one (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) (u v : Cap) :
    T k (bound 1) u v q = 1 + q * T k u v (bound (k+1)) q := by
  rw [T_step hk hq h u v (t:=bound 1) (by exact le_rfl)]
  simp only [down, Nat.sub_self,T_zero]
  ring

theorem T_delta (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) (a : ℕ) (u : Cap) (v : ℕ) :
    T k (bound (a+2)) u (bound v) q - T k (bound (a+1)) u (bound v) q =
      q^(a+2) * T k (bound k) (bound (v+a+1)) (bound (k+1)) q := by
  induction a generalizing u v with
  | zero =>
    rw [T_step hk hq h u (bound v) (t:=bound 2) (by exact Nat.le_succ 1),T_one hk hq h u (bound v)]
    change 1-q + q*T k (bound 1) (bound k) (bound (v+1)) q +
      q*T k u (bound v) (bound (k+1)) q - _ = _
    rw [T_one hk hq h]
    simp only [Nat.add_zero,Nat.zero_add]
    ring
  | succ a ih =>
    rw [T_step hk hq h u (bound v) (t:=bound (a+1+2)) (by exact Nat.succ_pos _),
        T_step hk hq h u (bound v) (t:=bound (a+1+1)) (by exact Nat.succ_pos _)]
    simp only [down,up,Nat.add_sub_cancel]
    have hi := ih (bound k) (v+1)
    rw [show v+1+a+1 = v+(a+1)+1 by omega] at hi
    rw [show a+1+2 = a+2+1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    linear_combination q * hi

theorem T_second (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1)
    (t u w v : Cap) (ht : t.pass 1) :
    T k t u v q - T k t w v q =
      q*(T k u v (bound (k+1)) q - T k w v (bound (k+1)) q) := by
  rw [T_step hk hq h u v ht,T_step hk hq h w v ht]
  ring

theorem B_step (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) (i : ℕ) :
    B k i q = B k (i+1) q - q^(i+k+2) * B k (i+k+1) q := by
  have hh := T_delta hk hq h (k+i-1) (bound (k+1)) (k+1)
  rw [show k+i-1+2 = k+(i+1) by omega,show k+i-1+1 = k+i by omega,
      show k+1+(k+i-1)+1 = k+(i+k+1) by omega] at hh
  have hs := T_second hk hq h (bound k) (bound (k+(i+1))) (bound (k+i)) (bound (k+1)) hk'
  rw [hh] at hs
  rw [show i+k+2=k+(i+1)+1 by omega,pow_succ]
  unfold B
  linear_combination -hs

theorem B_limit (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) :
    Tendsto (fun i => B k i q) atTop (𝓝 (total k q)) := cap_limit hk hq h _ _ _

theorem B_one (hq : 0 ≤ q) (h : 2*q < 1) :
    (1-q)*B 1 1 q - q^3*B 1 2 q = 1 := by
  have hh := T_delta (k:=1) (by decide) hq h 0 (bound 2) 2
  have h₁ := T_one (k:=1) (by decide) hq h (bound 2) (bound 2)
  unfold B
  linear_combination h₁ + q * hh

theorem B_two (hq : 0 ≤ q) (h : 2*q < 1) :
    (1-q)*B 2 1 q - q^2*B 2 2 q - q^4*B 2 3 q = 1 := by
  have h₁ := T_one (k:=2) (by decide) hq h (bound 3) (bound 3)
  have h₂ := T_delta (k:=2) (by decide) hq h 0 (bound 3) 3
  have h₃ := T_delta (k:=2) (by decide) hq h 1 (bound 3) 3
  unfold B
  linear_combination h₁ + h₂ + q*h₃

end
end LocalConvex
