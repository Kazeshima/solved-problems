import ConvexGrowth.Arm

/-! Quadratic and linear labels lie in different residue classes.
All positions congruent to two modulo four are left for the filler. -/
namespace ConvexGrowth

def pitch (D : ℕ) := (D+4)*D
def residue (off i e : ℕ) := off + 16*i + 8 + 8*e
def valley (D off i e j : ℕ) := i*pitch D + arm D (residue off i e) e j

variable {D off i e j r : ℕ}

theorem quad_mod (he : e ≤ 1) (j : ℕ) : quad e j % 8 ≠ 0 ∧ quad e j % 4 ≠ 2 := by
  have ht : ∀ a : Fin 2, ∀ b : Fin 8,
      quad a.val b.val % 8 ≠ 0 ∧ quad a.val b.val % 4 ≠ 2 := by decide
  have hh : quad e (j%8) % 8 = quad e j % 8 := by
    unfold quad
    have h₀ : (j%8)*(j%8+e)%8 = j*(j+e)%8 := by
      rw [Nat.mul_mod (j%8),Nat.mod_mod,Nat.mod_add_mod,← Nat.mul_mod]
    rw [← Nat.add_mod_mod 3 _ 8,h₀,Nat.add_mod_mod]
  have h₀ : quad e (j%8) % 8 ≠ 0 ∧ quad e (j%8) % 4 ≠ 2 :=
    ht ⟨e,by omega⟩ ⟨j%8,by omega⟩
  omega

theorem mod_eight {x y : ℕ} (hD : D%8=0) :
    (x*D + y)%8 = y%8 := by
  rw [Nat.add_mod,Nat.mul_mod _ D,hD]
  simp

theorem valley_mod (hD : D%8=0) (ho : off%8=0) (i e j : ℕ) :
    valley D off i e j % 8 = if j ≤ D then quad e j % 8 else 0 := by
  unfold valley pitch
  rw [← Nat.mul_assoc,mod_eight hD]
  unfold arm
  split
  · rfl
  · rw [line,mod_eight hD]
    unfold residue
    omega

theorem filler_free (hD : D%8=0) (ho : off%8=0) (he : e ≤ 1) (i j : ℕ) :
    valley D off i e j % 4 ≠ 2 := by
  have := valley_mod hD ho i e j
  have := quad_mod he j
  split_ifs at * <;> omega

theorem linear_position (hj : D < j) (off i e : ℕ) :
    valley D off i e j = (i*(D+4)+(j+e))*D + residue off i e := by
  unfold valley pitch arm
  rw [if_neg (by omega)]
  unfold line
  ring

theorem linear_mod (hj : D < j) (hc : off+16*r+16 ≤ D) (hi : i < r) (he : e ≤ 1) :
    valley D off i e j % D = residue off i e := by
  rw [linear_position hj,Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (by unfold residue; omega)

end ConvexGrowth
