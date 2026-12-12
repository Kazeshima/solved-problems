import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical scales for matching upper and lower bounds. The choice of
K by two binary logarithms places n between 2^(256*2^K) and
2^(512*2^K). The large constants keep all rounding explicit.
-/

namespace StateMaximum

structure Band (n K : ℕ) : Prop where
  large : 16 ≤ K
  lo : 2^(256*2^K) ≤ n
  hi : n ≤ 2^(512*2^K)

def width (K : ℕ) := 8192*2^K
def batch (K : ℕ) := 16*(K+2)

theorem width_pow (K : ℕ) : width K = 2^(K+13) := by
  rw [width,pow_add]
  norm_num
  ring

theorem width_pos (K : ℕ) : 0 < width K := by rw [width_pow]; positivity

theorem square_le_power {K : ℕ} (h : 4 ≤ K) : K^2 ≤ 2^K := by
  induction K, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ (2:ℕ) k]
    nlinarith

namespace Band
variable {n K h : ℕ} (B : Band n K)
include B

theorem square : K^2 ≤ 2^K := square_le_power (by have := B.large; omega)

theorem slack : K+16 ≤ 2^K := by nlinarith [B.square,B.large]

theorem pow_low {a : ℕ} (ha : a ≤ 256*2^K) : 2^a ≤ n :=
  le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ha) B.lo

theorem n_big : 4 ≤ n := by
  have he : 2^2 ≤ n := B.pow_low (by have := B.slack; omega)
  exact he

theorem n_square : n*n ≤ 2^(1024*2^K) := by
  refine (Nat.mul_le_mul B.hi B.hi).trans ?_
  rw [← pow_add,show 512*2^K+512*2^K = 1024*2^K by omega]

theorem width_power : (2 * width K)^(2*K) ≤ n := by
  rw [width_pow,show 2*2^(K+13) = 2^(K+14) by rw [pow_succ]; ring,← pow_mul]
  apply B.pow_low
  nlinarith [B.square,B.slack]

theorem generous : (2 * width K * (width K * 2^(11*2^K)) * batch K)^2 ≤ n := by
  have hh : batch K ≤ 2^(K+4) := by
    rw [batch,pow_add]
    norm_num
    have := B.slack
    omega
  rw [width_pow]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _).trans ?_
  rw [show 2*2^(K+13) = 2^(K+14) by rw [pow_succ]; ring]
  simp only [← pow_add,← pow_mul]
  apply B.pow_low
  have := B.slack
  omega

theorem h_large (hh : n ≤ width K*h) {a : ℕ} (ha : a ≤ 255*2^K) : 2^a ≤ h := by
  apply Nat.le_of_mul_le_mul_left _ (width_pos K)
  refine le_trans ?_ hh
  rw [width_pow,← pow_add]
  exact B.pow_low (by have := B.slack; omega)

theorem h_room (hh : n ≤ width K*h) : 2 * width K ^ 2 ≤ h := by
  rw [width_pow,← pow_mul,show 2*2^((K+13)*2) = 2^((K+13)*2+1) by rw [pow_succ]; ring]
  exact B.h_large hh (by have := B.slack; omega)

theorem h_batch (hh : n ≤ width K*h) : 2 * batch K ≤ h := by
  have he := B.h_large hh (a := K+5) (by have := B.slack; omega)
  rw [pow_add] at he
  unfold batch
  norm_num at he
  have := B.slack
  omega

theorem h_index (hh : n ≤ width K*h) : 2*K < h := by
  have := B.h_batch hh
  unfold batch at *
  omega

theorem batch_small : batch K ≤ n := by
  have he : 2^(K+4) ≤ n := B.pow_low (by have := B.slack; omega)
  rw [pow_add] at he
  unfold batch
  norm_num at he
  have := B.slack
  omega

theorem increment_room : width K * (K+2) ≤ n := by
  have hu : K+2 ≤ 2^K := by have := B.slack; omega
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [width_pow,← pow_add]
  exact B.pow_low (by have := B.slack; omega)

end Band
end StateMaximum
