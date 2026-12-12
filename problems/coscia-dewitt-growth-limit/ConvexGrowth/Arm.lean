import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Internal second differences of the two interlaced arms. All
coordinates here are relative to the base of one row. -/
namespace ConvexGrowth

def quad (e j : ℕ) := 3+j*(j+e)
def line (D C e j : ℕ) := (j+e)*D+C
def arm (D C e j : ℕ) := if j ≤ D then quad e j else line D C e j

variable {D C e i j : ℕ}

theorem quad_step (e j : ℕ) : quad e (j+1) = quad e j+(2*j+1+e) := by
  unfold quad
  ring

theorem line_step (D C e j : ℕ) : line D C e (j+1) = line D C e j+D := by
  unfold line
  ring

theorem arm_step (hC : 8 ≤ C) (hD : C+16 ≤ D) (e j : ℕ) :
    arm D C e j < arm D C e (j+1) := by
  unfold arm
  split_ifs with h h' h'
  · rw [quad_step]; omega
  · have := show j=D by omega
    subst j
    unfold quad line
    nlinarith
  · omega
  · rw [line_step]; omega

theorem arm_bend (hC : 8 ≤ C) (hD : C+16 ≤ D) (e j : ℕ) :
    arm D C e j + arm D C e (j+2) ≤ 2*arm D C e (j+1)+2 := by
  by_cases hu : j+2 ≤ D
  · simp only [arm,if_pos hu,if_pos (show j+1 ≤ D by omega),if_pos (show j ≤ D by omega)]
    unfold quad
    nlinarith
  by_cases hl : D < j
  · simp only [arm,if_neg hu,if_neg (show ¬ j+1 ≤ D by omega),if_neg (show ¬ j ≤ D by omega)]
    unfold line
    nlinarith
  by_cases he : j=D
  · subst j
    simp only [arm,if_neg hu,if_neg (show ¬ D+1 ≤ D by omega),if_pos (le_refl D)]
    unfold line quad
    nlinarith
  obtain rfl : D=j+1 := by omega
  simp only [arm,if_neg hu,if_pos (le_refl (j+1)),if_pos (show j ≤ j+1 by omega)]
  unfold line quad
  nlinarith

theorem arm_bottom (hD : 1 ≤ D) (C C' : ℕ) :
    arm D C 0 0 = arm D C' 1 0 ∧
    arm D C 0 1 + arm D C' 1 1 = 2*arm D C 0 0+3 := by
  simp [arm,hD,quad]

theorem through_start (hD : 2 ≤ D) (C : ℕ) :
    arm D C 0 1 = 4 ∧ arm D C 0 2 = 7 ∧
    arm D C 1 1 = 5 ∧ arm D C 1 2 = 9 := by
  simp [arm,hD,(show 1 ≤ D by omega),quad]

theorem arm_last (hi : i < j) (D C : ℕ) (he : e ≤ 1) :
    let b := i*((D+4)*D)
    let L := (j-i)*(D+4)-e
    b + arm D C e L = j*((D+4)*D) + C ∧
    arm D C e (L-1) + D = arm D C e L := by
  have hh : D+4 ≤ (j-i)*(D+4) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (D+4) (show 1 ≤ j-i by omega)
  let L := (j-i)*(D+4)-e
  have hl : D+2 ≤ L := by unfold L; omega
  change _ + arm D C e L = _ ∧ arm D C e (L-1) + D = arm D C e L
  simp only [arm,if_neg (show ¬ L ≤ D by omega),if_neg (show ¬ L-1 ≤ D by omega)]
  unfold line
  have hr : L+e = (j-i)*(D+4) := by unfold L; omega
  rw [hr]
  constructor
  · rw [Nat.mul_assoc (j-i) (D+4),← Nat.add_assoc,← Nat.add_mul,
      Nat.add_sub_of_le hi.le]
  · have h₀ : (j-i)*(D+4) = (L-1+e)+1 := by omega
    rw [h₀]
    ring

end ConvexGrowth
