import Finch.Tail
import Mathlib.Data.Nat.Log

namespace Finch

variable {q r s t n : ℕ} {a f h : ℕ → ℕ}

theorem Cascade.tail_step (c : Cascade q a) (ht : t ≤ 2^r) :
    tail a (r+1) t = q * tail a r t := by
  have he := c.block (r := r) (j := 2^r-t) (Nat.sub_le _ _)
  rw [show 2^r+(2^r-t) = 2^(r+1)-t by rw [pow_succ']; omega] at he
  unfold tail
  rw [Nat.mul_sub,he,c.pow,c.pow,pow_succ',add_mul,one_mul]
  omega

theorem Cascade.tail_scale (c : Cascade q a) (hr : s ≤ r) (ht : t ≤ 2^s) :
    tail a r t = q^(r-s) * tail a s t := by
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r hs ih =>
    have h := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hs
    rw [c.tail_step (ht.trans h),ih,show r+1-s = r-s+1 by omega,pow_succ',mul_assoc]

theorem Cascade.tail_dyadic (c : Cascade q a) (hr : s ≤ r) :
    tail a r (2^s) = q^(r-s)*(q+1)^s := by
  rw [c.tail_scale hr le_rfl]
  simp [tail,c.zero,c.pow]

theorem Cascade.error (c : Cascade q a) (d : Drift q f h) (hn : n ≤ 2^r) :
    f n ≤ a n + tail a r (budget h r) ∧ a n ≤ f n + tail a r (budget h r) := by
  obtain ⟨hl,hu⟩ := c.compare d hn
  refine ⟨le_trans hu (c.window (by omega) (by omega)),?_⟩
  have he := c.window (x := n-budget h r) (t := budget h r) hn (by omega)
  omega

/-- Uniform error over the entire binary block, valid for variable shifts. -/
theorem Cascade.modulus (c : Cascade q a) (d : Drift q f h) (hn : n ≤ 2^r)
    (hs : s ≤ r) (hb : budget h r ≤ 2^s) :
    f n ≤ a n + q^(r-s)*(q+1)^s ∧ a n ≤ f n + q^(r-s)*(q+1)^s := by
  have he := c.error d hn
  have hh := c.tail_mono (r := r) hb
  rw [c.tail_dyadic hs] at hh
  omega

theorem budget_one (r : ℕ) : budget (fun _ => 1) r = r := by
  induction r <;> simp_all [budget]

theorem A_le_B (n : ℕ) : A n ≤ B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨i,hi,hu⟩ : ∃ i : ℕ, 2^i ≤ n ∧ n < 2^(i+1) :=
      ⟨Nat.log 2 n,Nat.pow_log_le_self _ hn,Nat.lt_pow_succ_log_self (by decide) _⟩
    rw [pow_succ'] at hu
    obtain ⟨j,hj,rfl⟩ : ∃ j, j < 2^i ∧ n = 2^i+j := ⟨n-2^i,by omega,by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | ho
    · simp [A_pow,B_pow]
    · have h₁ := ih j (by omega)
      have h₂ : B j ≤ B (j+1) := B_mono (by omega)
      rw [A_block hj.le,B_block ho hj]
      omega

theorem shifted_error (hn : n ≤ 2^r) : B n - A n ≤ tail A r r := by
  have h := (standard.error toothpick_drift hn).1
  rw [budget_one] at h
  omega

end Finch
