import LocalConvex.Shape

/-! Rounding the entries and lifting through the same bins. -/
namespace ConvexLarge
open List LocalConvex

variable {m a b c k J : ℕ} {p : List ℕ}

theorem round_up (hm : 0 < m) (h : a+c ≤ 2*b+k) :
    a/m+c/m ≤ 2*(b/m)+(k/m+2) := by
  have hh : m*(a/m+c/m) < m*(2*(b/m)+(k/m+2)+1) := by
    have := Nat.mod_lt b hm
    have := Nat.mod_lt k hm
    have := Nat.div_add_mod b m
    have := Nat.div_add_mod k m
    have := Nat.mul_div_le a m
    have := Nat.mul_div_le c m
    simp only [Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_two,Nat.mul_one]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)

theorem round_down (hm : 0 < m) (hk : m*(J+2) ≤ k+2) (h : a/m+c/m ≤ 2*(b/m)+J) :
    a+c ≤ 2*b+k := by
  have hh := Nat.mul_le_mul_left m h
  have := Nat.mod_lt a hm
  have := Nat.mod_lt c hm
  have := Nat.div_add_mod a m
  have := Nat.div_add_mod c m
  have := Nat.mul_div_le b m
  simp only [Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_two] at hh hk
  omega

theorem quotient_good (hm : 0 < m) (h : Good k p) :
    Good (k/m+2) (p.map (· /m)) := by
  induction p with
  | nil => exact good_short (by simp)
  | cons a t ih =>
    match t with
    | [] => exact good_short (by simp)
    | [_] => exact good_short (by simp)
    | b::c::r =>
      obtain ⟨hl,ht⟩ := good_cons.mp h
      exact good_cons.mpr ⟨round_up hm hl,ih ht⟩

theorem lift_good (hm : 0 < m) (hk : m*(J+2) ≤ k+2) (h : Good J (p.map (· /m))) :
    Good k p := by
  intro l a b c r he
  rw [he,map_append,map_cons,map_cons,map_cons] at h
  exact round_down hm hk (h _ _ _ _ _ rfl)

end ConvexLarge
