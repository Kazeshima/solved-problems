import StateMaximum.Window

/-! Explicit thresholds for bounding the largest current rank. -/

open Real
noncomputable section

namespace StateMaximum.RandomBlock

def divisor (j : ℕ) := 2^(3*2^j+j+7)
def limits (h j : ℕ) := h / divisor j

private theorem divisor_rec (j : ℕ) :
    4 * divisor (j+1) * 2^(j+4) = (divisor j)^2 := by
  unfold divisor
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add,← pow_mul,pow_succ (2:ℕ) j]
  congr 1
  omega

theorem limit_upper (h j : ℕ) : h < divisor j * (limits h j + 1) :=
  Nat.lt_mul_div_succ h (by unfold divisor; positivity)

theorem limit_decay {h b : ℕ} (hb : h ≤ 2*b) (j : ℕ) :
    2^(j+4) * limits h j ^ 2 ≤ b * (limits h (j+1)+1) := by
  have he : limits h j * divisor j ≤ h := Nat.div_mul_le_self h _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * divisor (j+1) by unfold divisor; positivity)
  calc
    _ = (limits h j * divisor j)^2 := by
      rw [← mul_assoc,divisor_rec,mul_pow,mul_comm]
    _ ≤ h^2 := Nat.pow_le_pow_left he _
    _ ≤ (4*b) * (divisor (j+1) * (limits h (j+1) + 1)) := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (limit_upper _ _).le
    _ = _ := by ring

theorem limit_zero {h m K : ℕ} (W : Window h m K) : limits h K = 0 := by
  have hm : h ≤ 3^(m+1) := by
    have hu := exp_le_three (m+1)
    rw [Nat.cast_succ] at hu
    exact_mod_cast W.hi.trans hu
  apply Nat.div_eq_of_lt
  calc
    _ ≤ _ := hm
    _ ≤ ((2:ℕ)^3)^(m+1) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(3*(m+1)) := (pow_mul _ _ _).symm
    _ < divisor K := by
      unfold divisor
      exact pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (by have := W.log2_lo; omega)

end StateMaximum.RandomBlock
