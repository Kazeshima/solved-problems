import Rhombus.Formula

/-!
# A simultaneous recurrence for every column of A233332

A forward difference with multiplier r means E-r, where E is the row shift.
The factorization avoids the large coefficients of the order-13 recurrence.
-/

namespace Rhombus.Corona
noncomputable section

def step (r : ℚ) (f : ℕ → ℚ) (n : ℕ) : ℚ := f (n+1) - r * f n

def difference (r : ℚ) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f => f
  | d+1, f => step r (difference r d f)

/-- (E−4)^5 (E−2)^6 (E−1)^2. -/
def annihilator (f : ℕ → ℚ) : ℕ → ℚ :=
  difference 4 5 (difference 2 6 (difference 1 2 f))

private theorem step_comm (r s : ℚ) (f : ℕ → ℚ) :
    step r (step s f) = step s (step r f) := by
  funext n
  unfold step
  ring

private theorem commute_one (r s : ℚ) (d : ℕ) (f : ℕ → ℚ) :
    step r (difference s d f) = difference s d (step r f) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [difference, step_comm, ih, difference]

theorem commute (r s : ℚ) (a b : ℕ) (f : ℕ → ℚ) :
    difference r a (difference s b f) = difference s b (difference r a f) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [difference, ih, commute_one]

theorem difference_zero (r : ℚ) (d : ℕ) : difference r d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [difference, ih]
    ext n
    simp [step]

theorem difference_linear (r : ℚ) (d : ℕ) (f g h : ℕ → ℚ) :
    difference r d (f-g+h) = difference r d f - difference r d g + difference r d h := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [difference, ih]
    funext n
    simp only [step,Pi.add_apply,Pi.sub_apply]
    ring

private theorem modulate (r : ℚ) (d : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    difference r d (fun m => r^m * f m) n = r^(n+d) * difference 1 d f n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [difference,step,ih]
    rw [show n+1+d = n+d+1 by omega, show n+(d+1) = n+d+1 by omega, pow_succ]
    ring

theorem tail_congr {f g : ℕ → ℚ} (r : ℚ) (d : ℕ) (n : ℕ)
    (h : ∀ m ≥ n, f m = g m) :
    difference r d f n = difference r d g n := by
  induction d generalizing n with
  | zero => exact h n le_rfl
  | succ d ih =>
    rw [difference,difference,step,step,ih n h,ih (n+1) (fun m hm => h m (by omega))]

private theorem fifth (f : ℕ → ℚ) (n : ℕ) :
    difference 1 5 f n =
      f (n+5) - 5*f (n+4) + 10*f (n+3) - 10*f (n+2) + 5*f (n+1) - f n := by
  simp only [difference,step]
  ring

private theorem sixth (f : ℕ → ℚ) (n : ℕ) :
    difference 1 6 f n =
      f (n+6) - 6*f (n+5) + 15*f (n+4) - 20*f (n+3) +
      15*f (n+2) - 6*f (n+1) + f n := by
  rw [difference, step, fifth, fifth]
  ring

def quartic (k : ℚ) (n : ℕ) := mainTerm n k ((n:ℚ)-k) / 16
def quintic (k : ℚ) (n : ℕ) := allPenalty n k / 8

set_option maxHeartbeats 800000 in
theorem quartic_zero (k : ℚ) :
    difference 4 5 (fun n => 4^n * quartic k n) = 0 := by
  funext n
  rw [modulate, fifth, Pi.zero_apply]
  unfold quartic mainTerm W tri
  push_cast
  ring

set_option maxHeartbeats 1400000 in
theorem quintic_zero (k : ℚ) :
    difference 2 6 (fun n => 2^n * quintic k n) = 0 := by
  funext n
  rw [modulate, sixth, Pi.zero_apply]
  unfold quintic allPenalty penalty
  push_cast
  ring

private theorem linear_zero : difference 1 2 (fun n => (n : ℚ)-2) = 0 := by
  funext n
  simp only [difference,step,Pi.zero_apply]
  push_cast
  ring

/-- Every column of A233332 satisfies this recurrence starting with its first row. -/
theorem column_recurrence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    annihilator (fun m => total m k) n = 0 := by
  let f : ℕ → ℚ := fun m => 4^m * quartic k m
  let g : ℕ → ℚ := fun m => 2^m * quintic k m
  let h : ℕ → ℚ := fun m => (m:ℚ)-2
  have he : annihilator (fun m => total m k) n = annihilator (f-g+h) n := by
    apply tail_congr
    intro m hm
    apply tail_congr
    intro j hj
    apply tail_congr
    intro i hi
    exact total_formula i k hk (by omega)
  rw [he]
  have hf : difference 4 5 f = 0 := quartic_zero k
  have hg : difference 2 6 g = 0 := quintic_zero k
  have hh : difference 1 2 h = 0 := linear_zero
  unfold annihilator
  rw [difference_linear, difference_linear, difference_linear,
      commute 4 2, commute 4 1, hf, commute 2 1 6 2 g, hg, hh]
  simp only [difference_zero, sub_zero, add_zero, Pi.zero_apply]

end
end Rhombus.Corona
