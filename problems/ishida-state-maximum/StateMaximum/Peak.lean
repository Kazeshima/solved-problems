import StateMaximum.Small
import StateMaximum.Comparison
import StateMaximum.LogWindow

/-!
For any maximizing index of V the trial length is large enough
for the random construction, and the loss of one rank costs at
most a factor 8n. The comparison uses the next term of V directly.
-/

open Real StateMaximum.RandomBlock
noncomputable section

namespace StateMaximum.Band
variable {n K h : ℕ} (B : Band n K)
include B

private theorem h_exp (hh : n ≤ width K*h) (x : ℕ) (hx : 2*x ≤ 255*2^K) :
    exp x ≤ h := by
  have hu := B.h_large hh hx
  rw [pow_mul] at hu
  have hv : 3^x ≤ h := le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _) hu
  exact (exp_le_three x).trans (by exact_mod_cast hv)

theorem h_huge (hh : n ≤ width K*h) : exp 100000 ≤ h := by
  have hk : 65536 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) B.large
  have hu := B.h_exp hh 100000 (by omega)
  rwa [show ((100000:ℕ):ℝ) = 100000 by norm_num] at hu

theorem mag_le (hh : n ≤ width K*h) (hs : h ≤ n) : magnitude h ≤ 512*2^K := by
  have he : exp (magnitude h) ≤ exp ((512*2^K:ℕ):ℝ) := by
    refine (log_window (B.h_huge hh)).lo.trans ?_
    exact le_trans (by exact_mod_cast hs.trans B.hi) (exp_ge_two _)
  exact_mod_cast exp_le_exp.mp he

theorem levels_le (hh : n ≤ width K*h) (hs : h ≤ n) : levels h ≤ K+10 := by
  have hv := (log_window (B.h_huge hh)).large
  unfold levels
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [pow_add]
  norm_num
  have := B.mag_le hh hs
  have := B.slack
  omega

theorem peak_cost (hh : n ≤ width K*h) (hs : h ≤ n)
    (hi : ∀ i ≤ n, point n i ≤ point n h) :
    let b := cut h (magnitude h) (levels h)
    (b+1)^(n-h) ≤ 8*n * b^(n-h) := by
  let b := cut h (magnitude h) (levels h)
  have W := log_window (B.h_huge hh)
  have hp : 0 < b := Nat.zero_lt_one.trans W.cut_pos
  have hb : b ≤ h := Nat.sub_le _ _
  have hn := B.n_big
  refine transfer_ratio hp hb ?_ (peak_ratio (by omega) (hp.trans_le hb) hs hi)
  have he : h - b ≤ width K := by
    unfold b
    have := W.cut_lo
    have := B.mag_le hh hs
    unfold width
    omega
  have hv : width K^2 ≤ b := by
    have hu := B.h_room hh
    have hs' : h ≤ 2*b := W.cut_half
    omega
  calc
    _ ≤ (width K*h)*width K :=
      Nat.mul_le_mul ((Nat.sub_le _ _).trans hh) he
    _ = width K^2 * h := by ring
    _ ≤ _ := Nat.mul_le_mul hv (Nat.le_succ _)

end StateMaximum.Band
