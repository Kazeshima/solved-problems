import Finch.Blocks
import Finch.Shifted

/-! A comparison principle for binary recurrences with variable time offsets. -/

namespace Finch

structure Cascade (q : ℕ) (a : ℕ → ℕ) : Prop where
  positive : 1 ≤ q
  zero : a 0 = 0
  mono : Monotone a
  block : ∀ {r j : ℕ}, j ≤ 2^r → a (2^r+j) = (q+1)^r + q*a j

/-- At each level h r controls both early and late shifts. No fixed
set of offsets, exact weights, or recursion within the band is required. -/
structure Drift (q : ℕ) (f h : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  bound : ∀ {r j : ℕ}, j ≤ 2^r →
    (q+1)^r + q*f (j-h r) ≤ f (2^r+j) ∧
    f (2^r+j) ≤ (q+1)^r + q*f (min (j+h r) (2^r))

def budget (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => budget h r + h r

variable {q : ℕ} {a f h : ℕ → ℕ}

theorem Cascade.pow (c : Cascade q a) (r : ℕ) : a (2^r) = (q+1)^r := by
  simpa [c.zero] using c.block (r := r) (j := 0) (Nat.zero_le _)

theorem Cascade.compare (c : Cascade q a) (d : Drift q f h) {r n : ℕ} (hn : n ≤ 2^r) :
    a (n-budget h r) ≤ f n ∧ f n ≤ a (min (n+budget h r) (2^r)) := by
  induction r generalizing n with
  | zero =>
    have hh := c.pow 0
    rw [pow_zero,pow_zero] at hh
    rw [pow_zero] at hn
    interval_cases n <;> simp [budget,c.zero,d.zero,d.one,hh]
  | succ r ih =>
    rw [pow_succ'] at hn
    rw [budget,pow_succ']
    by_cases hw : n ≤ 2^r
    · exact ⟨le_trans (c.mono (by omega)) (ih hw).1,
        le_trans (ih hw).2 (c.mono (by omega))⟩
    obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ 2^r ∧ n = 2^r+j := ⟨n-2^r,by omega,by omega⟩
    have e := d.bound hj
    constructor
    · have hp := (ih (n := j-h r) (by omega)).1
      refine le_trans ?_ e.1
      have hh := Nat.mul_le_mul_left q hp
      have hv := c.block (r := r) (j := j-h r-budget h r) (by omega)
      exact le_trans (c.mono (by omega : 2^r+j-(budget h r+h r) ≤
        2^r+(j-h r-budget h r))) (by omega)
    · have hp := (ih (n := min (j+h r) (2^r)) (by omega)).2
      refine le_trans e.2 ?_
      have hh := Nat.mul_le_mul_left q hp
      have hv := c.block (r := r) (j := min (min (j+h r) (2^r)+budget h r) (2^r)) (by omega)
      refine le_trans (b := a (2^r+min (min (j+h r) (2^r)+budget h r) (2^r))) ?_ (c.mono (by omega))
      omega

theorem standard : Cascade 3 A := ⟨by decide,A_zero,A_mono,fun h => A_block h⟩

theorem toothpick_drift : Drift 3 B (fun _ => 1) := by
  refine ⟨B_zero,B_one,?_⟩
  intro r j hj
  change 4^r + 3*B (j-1) ≤ B (2^r+j) ∧ B (2^r+j) ≤ 4^r + 3*B (min (j+1) (2^r))
  have hl := B_mono (Nat.sub_le j 1)
  have hu : B j ≤ B (j+1) := B_mono (by omega)
  rcases Nat.eq_zero_or_pos j with rfl | ho
  · rw [add_zero,B_pow]
    simp
  rcases hj.eq_or_lt with rfl | ht
  · rw [min_eq_right (by omega), ← two_mul, ← pow_succ', B_pow, B_pow, pow_succ' 4]
    rw [B_pow] at hl
    omega
  · rw [B_block ho ht,min_eq_left (by omega)]
    omega

end Finch
