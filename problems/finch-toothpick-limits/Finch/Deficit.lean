import Finch.Average

namespace Finch

noncomputable section

theorem deficit_step {r t : ℕ} (ht : t < 2^r) :
    tail B (r+1) t = 2*tail B r t + tail B r (t-1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ho
  · simp [tail]
  have h₁ := B_mono (Nat.sub_le (2^r) t)
  have h₂ := B_mono (Nat.sub_le (2^r) (t-1))
  rw [B_pow] at h₁ h₂
  unfold tail
  rw [B_pow,B_pow,pow_succ' 4,pow_succ' 2,
    show 2*2^r-t = 2^r+(2^r-t) by omega,B_block (by omega) (by omega),
    show 2^r-t+1 = 2^r-(t-1) by omega]
  omega

theorem avg_tail_step {s t : ℕ} (ht : t < 2^s) (r : ℕ) :
    avg (r+1) (fun i => (tail A (s+(r+1)) (t-i):ℝ)) =
      2*avg r (fun i => (tail A (s+r) (t-i):ℝ)) +
        avg r (fun i => (tail A (s+r) (t-1-i):ℝ)) := by
  have hh : 2^s ≤ (2:ℕ)^(s+r) := pow_le_pow_right₀ (by decide) (by omega)
  have he : (fun i => (tail A (s+(r+1)) (t-i):ℝ)) =
      fun i : ℕ => 3*(tail A (s+r) (t-i):ℝ) := by
    funext i
    rw [←Nat.add_assoc,standard.tail_step (by omega)]
    push_cast
    rfl
  rw [he,avg_mul,avg]
  have hx : (fun i : ℕ => (tail A (s+r) (t-(i+1)):ℝ)) =
      fun i : ℕ => (tail A (s+r) (t-1-i):ℝ) := by
    funext i
    rw [show t-(i+1) = t-1-i by omega]
  rw [hx]
  ring

theorem deficit {s t : ℕ} (ht : t < 2^s) (r : ℕ) :
    (tail B (s+r) t:ℝ) ≤ avg r (fun i => (tail A (s+r) (t-i):ℝ)) := by
  induction r generalizing t with
  | zero =>
    simp only [avg,Nat.sub_zero,Nat.add_zero,tail,A_pow,B_pow]
    exact_mod_cast Nat.sub_le_sub_left (A_le_B _) _
  | succ r ih =>
    have hh : 2^s ≤ (2:ℕ)^(s+r) := pow_le_pow_right₀ (by decide) (by omega)
    rw [avg_tail_step ht,←Nat.add_assoc,deficit_step (ht.trans_le hh)]
    push_cast
    linarith [ih ht,ih (t := t-1) (by omega)]

end
end Finch
