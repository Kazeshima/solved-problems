import LastEntry.Binomial

/-! The two simple prefix operators coincide with the unticked and
ticked parts of the unweighted growth matrix. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

def stay := quiet 1 1
def promote := fast 1 1 1 - stay

variable (n : ℕ) (u : Col)

theorem stay_apply : stay u n = u (n+1) + (n : ℤ) * u n := by
  rw [stay,quiet_apply]
  cases n <;> simp [mu]

theorem promote_apply : promote u n = u n + ∑ j ∈ range n, (j+1 : ℤ) * u j := by
  change fast 1 1 1 u n - stay u n = _
  rw [fast_apply,slow_apply,stay_apply]
  simp only [mu]
  ring

theorem front_stay : front (stay u) = front u + stay (front u) := by
  funext k
  change stay u (k+1) = u (k+1) + stay (front u) k
  rw [stay_apply,stay_apply]
  change u (k+1+1) + _ = u (k+1) + (u (k+1+1) + (k:ℤ)*u (k+1))
  push_cast
  ring

theorem front_promote : front (promote u) = stay u + promote u := by
  funext k
  change promote u (k+1) = stay u k + promote u k
  rw [promote_apply,stay_apply,promote_apply,sum_range_succ]
  ring

theorem zero_step : zeroEnd (n+1) u = zeroEnd n (stay u) := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    cases n with
    | zero =>
      rw [zero_binom,zero_base,stay_apply,binom]
      simp [zero_base]
      rfl
    | succ n =>
      rw [zero_binom,binom_step,zero_binom,front_stay]
      apply binom_congr
      intro i hi
      dsimp only
      rw [ih i (by omega),zero_linear]

theorem one_step : oneEnd n u = zeroEnd n (promote u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [one_base,zero_base,promote_apply]
    | succ n =>
      rw [one_binom,zero_binom,front_promote]
      apply binom_congr
      intro i hi
      dsimp only
      rw [ih i (by omega),zero_step,zero_linear]

end LastEntry
