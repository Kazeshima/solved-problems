import ConvexGrowth.Arm

/-! Give labels of one arm a small color set so labels of the same
color are more than D/4 apart. Use one extra color for the linear tail. -/
namespace ConvexGrowth

def color (D R j : ℕ) := if j ≤ D then j%R else R

variable {i j D C e R : ℕ}

theorem mod_separated (h : i < j) (he : i%R = j%R) : i+R ≤ j := by
  have ha := Nat.div_add_mod i R
  have hb := Nat.div_add_mod j R
  have hl : i/R < j/R := by
    by_contra hn
    have := Nat.mul_le_mul_left R (show j/R ≤ i/R by omega)
    omega
  have hu := Nat.mul_le_mul_left R (show i/R+1 ≤ j/R by omega)
  rw [Nat.mul_succ] at hu
  omega

theorem color_bound (D j : ℕ) (hR : 0 < R) : color D R j < R+1 := by
  have := Nat.mod_lt j hR
  unfold color
  split <;> omega

theorem color_spread (hD : 0 < D) (hR : D < R*R) (hh : color D R i = color D R j)
    (hi : i < j) (C e : ℕ) : arm D C e i+D/4 < arm D C e j := by
  have hu : 0 < R := by
    by_contra hn
    simp [show R=0 by omega] at hR
  have h₁ := Nat.mod_lt i hu
  have h₂ := Nat.mod_lt j hu
  unfold arm
  unfold color at hh
  split_ifs at * with hi' hj' hj' <;> try omega
  · have hs := mod_separated hi hh
    have ht := Nat.mul_le_mul hs (Nat.add_le_add_right hs e)
    unfold quad
    nlinarith [show D/4 ≤ D by omega]
  · have hs := Nat.mul_le_mul_right D (show i+e+1 ≤ j+e by omega)
    rw [Nat.succ_mul] at hs
    unfold line
    omega

theorem same_shift {s s' : ℕ} (hD : 0 < D) (hR : D < R*R)
    (hs : s ≤ D/4) (hs' : s' ≤ D/4) (hh : color D R i = color D R j)
    (he : s + arm D C e i = s' + arm D C e j) : s=s' := by
  rcases lt_trichotomy i j with hi|hi|hi
  · have := color_spread hD hR hh hi C e
    omega
  · subst j
    omega
  · have := color_spread hD hR hh.symm hi C e
    omega

end ConvexGrowth
