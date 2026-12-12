import Rhombus.Weights

/-!
# Products of complementary sector weights
-/

namespace Rhombus.Corona
noncomputable section

theorem ways_positive (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g) (hs : g < n) :
    2 * ways n g = 2^g := by
  have h := ways_formula n g hn (by omega)
  simp only [w,correction,if_neg (by omega : g ≠ 0),if_neg (by omega : ¬ n ≤ g),
    mul_one, sub_zero] at h
  rw [mul_comm _ ((2:ℚ)^n)] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0)) h

theorem ways_full (n : ℕ) (hn : 2 ≤ n) :
    2 * ways n n = 2^n - 2 := by
  have h := ways_formula n n hn (by omega)
  simp only [w,correction,if_neg (by omega : n ≠ 0), if_pos le_rfl, tsub_self,
    Nat.cast_zero,zero_add,mul_one] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0)) h

def halfUnit (n : ℕ) : ℚ := 2^n / 4

theorem ways_complement (n a b : ℕ) (hn : 2 ≤ n) (he : a+b = n) :
    ways n a * ways n b = halfUnit n + (if a = 0 then halfUnit n - 1 else 0)
      + (if b = 0 then halfUnit n - 1 else 0) := by
  by_cases ha : a = 0
  · have hb : b = n := by omega
    rw [ha,hb,ways_zero n hn,one_mul,if_pos rfl,if_neg (by omega : n ≠ 0)]
    unfold halfUnit
    linarith [ways_full n hn]
  by_cases hb : b = 0
  · have ha' : a = n := by omega
    rw [ha',hb,ways_zero n hn,mul_one,if_neg (by omega : n ≠ 0),if_pos rfl]
    unfold halfUnit
    linarith [ways_full n hn]
  rw [if_neg ha,if_neg hb,add_zero,add_zero]
  have h := congrArg₂ (· * ·) (ways_positive n a hn (by omega) (by omega))
    (ways_positive n b hn (by omega) (by omega))
  dsimp only at h
  rw [← pow_add, he] at h
  unfold halfUnit
  linarith

end
end Rhombus.Corona
