import Finch.Cascade
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Finch

/-- Binary population count, including zero. -/
def ones (n : ℕ) : ℕ := if n = 0 then 0 else ones (n/2)+n%2
termination_by n
decreasing_by omega

@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; simp

theorem ones_even (n : ℕ) : ones (2*n) = ones n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ones,if_neg (by omega),show 2*n/2 = n by omega,show 2*n%2 = 0 by omega,add_zero]

theorem ones_odd (n : ℕ) : ones (2*n+1) = ones n+1 := by
  rw [ones,if_neg (by omega),show (2*n+1)/2 = n by omega,show (2*n+1)%2 = 1 by omega]

theorem ones_append {r j : ℕ} (hj : j < 2^r) :
    ones (2^r+j) = ones j + 1 := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero] at hj
    rw [show j = 0 by omega,pow_zero,show 1+0 = 2*0+1 by rfl,ones_odd]
  | succ r ih =>
    rw [pow_succ'] at hj ⊢
    have hh := ih (j := j/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · have h := ones_even (j/2)
      rw [show 2*(j/2) = j by omega] at h
      rw [show 2*2^r+j = 2*(2^r+j/2) by omega,ones_even,h,hh]
    · have h := ones_odd (j/2)
      rw [show 2*(j/2)+1 = j by omega] at h
      rw [show 2*2^r+j = 2*(2^r+j/2)+1 by omega,ones_odd,h,hh]

def mass (q n : ℕ) := ∑ i ∈ Finset.range n, q^ones i

@[simp] theorem mass_zero (q : ℕ) : mass q 0 = 0 := by simp [mass]
@[simp] theorem mass_one (q : ℕ) : mass q 1 = 1 := by simp [mass]

theorem mass_succ (q n : ℕ) : mass q (n+1) = mass q n + q^ones n := by
  simp only [mass,Finset.sum_range_succ]

theorem mass_even (q n : ℕ) : mass q (2*n) = (q+1)*mass q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,mass_succ q (2*n+1),mass_succ q (2*n),ones_odd,
      ones_even,pow_succ,ih,mass_succ q n]
    ring

theorem mass_odd (q n : ℕ) : mass q (2*n+1) = q*mass q n + mass q (n+1) := by
  rw [mass_succ,mass_even,ones_even,mass_succ q n]
  ring

theorem mass_pow (q r : ℕ) : mass q (2^r) = (q+1)^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',mass_even,ih,pow_succ']

theorem mass_cascade {q : ℕ} (hq : 1 ≤ q) : Cascade q (mass q) := by
  refine ⟨hq,mass_zero _,monotone_nat_of_le_succ (fun i => ?_),?_⟩
  · rw [mass_succ]
    omega
  · intro r j hj
    induction j with
    | zero => simp [mass_pow]
    | succ j ih =>
      rw [←Nat.add_assoc,mass_succ,ih (by omega),ones_append hj,mass_succ q j,pow_succ]
      ring

end Finch
