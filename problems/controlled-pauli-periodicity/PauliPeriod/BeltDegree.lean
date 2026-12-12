import PauliPeriod.Belt

/-! A logarithmic lower bound on periodicity after alternating the short array. -/

namespace PauliPeriod

theorem belt_degree {m : ℕ} (i : ℕ) (l : i ≤ m) :
    Lead (fun t => (belt m t).1 ⟨i, by omega⟩) (2*i) := by
  induction i with
  | zero =>
    simp only [mul_zero]
    exact funext (belt_head m)
  | succ i ih =>
    rw [Nat.mul_succ]
    apply ((ih (by omega)).shift 1).integrate
    funext t
    rw [show 2 = 2^1 by decide, dyadic]
    simp only [pow_one]
    rw [show t+2 = t+1+1 by omega]
    conv_lhs => rw [belt_right m (t+1), belt_right m t, belt_left m (t+1)]
    simp only [Pi.add_apply, conveyor_succ _ _ l]
    rw [← add_assoc, cancel₂, add_right_comm, cancel, zero_add]

theorem belt_fixed (m : ℕ) (t : ℕ) :
    (alternate (halves (conveyor m)) ^ 2 ^ (t+1)) 0 = 0 := by
  have g : (alternate (halves (conveyor m)) ^ 2) 0 = 0 := by
    change (alternate (halves (conveyor m)) ^ 2) (0,0,0) = (0,0,0)
    rw [alt_step]
    simp [halves]
  rw [pow_succ', pow_mul]
  generalize 2^t = n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, g]

theorem belt_nonconstant (r : ℕ) :
    ¬ ∃ d, ∀ x, (alternate (halves (conveyor (2^r))) ^ 2 ^ (r+2)) x = x+d := by
  rintro ⟨d,h⟩
  have e := (h 0).symm.trans (belt_fixed _ (r+1))
  rw [zero_add] at e
  subst d
  have w := h (1,0,(1,0))
  rw [add_zero, show 2^(r+2) = 2*2^(r+1) by rw [pow_succ' _ (r+1)],
    pow_mul, alt_pow] at w
  have q := belt_degree (2^r) le_rfl
  rw [← pow_succ'] at q
  have z := q.flip 0
  have v : orbit (halves (conveyor (2^r))) 1 0 (1,0) (2^(r+1)) = (0,(1,0)) :=
    congrArg Prod.snd w
  simp only [zero_add, belt, v, orbit_zero, cancel] at z
  exact (zero_ne_one : (0 : Bit) ≠ 1) z

end PauliPeriod
