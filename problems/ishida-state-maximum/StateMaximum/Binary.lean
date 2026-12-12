import StateMaximum.Band

/-!
Select the scale using the integer binary logarithm twice.
The lower bound on the second logarithm is equivalent to n ≥ 2^(2^24).
-/

namespace StateMaximum

def correction (n : ℕ) := Nat.log 2 (Nat.log 2 n) - 8

theorem in_band {n : ℕ} (hbig : 24 ≤ Nat.log 2 (Nat.log 2 n)) :
    Band n (correction n) := by
  have hn : n ≠ 0 := by
    intro he
    simp [he] at hbig
  have hl : Nat.log 2 n ≠ 0 := by
    intro he
    simp [he] at hbig
  have hv : Nat.log 2 (Nat.log 2 n) = 8 + correction n := by unfold correction; omega
  have hw : (Nat.log 2 (Nat.log 2 n)).succ = 9 + correction n := by omega
  refine ⟨by unfold correction; omega, ?_, ?_⟩
  · have hs := Nat.pow_log_le_self 2 hl
    rw [hv,pow_add] at hs
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (Nat.pow_log_le_self 2 hn)
  · have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n)
    rw [hw,pow_add] at hs
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hs)

end StateMaximum
