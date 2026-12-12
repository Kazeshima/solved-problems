import Mathlib.Order.MinMax
import Mathlib.Data.Fin.Basic

/-! Each letter y has 2D+1 slots for adjacent labels. The lower
and upper neighbors are consecutive runs separated by copies of y.
The degree cutoffs are chosen to give equal reverse multiplicities. -/
namespace ConvexLarge

abbrev Slot (D : ℕ) := Fin (2*D+1)
abbrev Place (L D : ℕ) := Fin L × Slot D

def below (D y : ℕ) := min D ((y+D)/(D+1))
def above (L D y : ℕ) := min D (min (1+y/D) (L-1-y))

variable {L D x y d : ℕ}

theorem below_spec : d ≤ below D y ↔ d ≤ D ∧ d*(D+1) ≤ y+D := by
  rw [below,le_min_iff,Nat.le_div_iff_mul_le (by omega)]

theorem above_spec (hd : 0 < d) (hD : 0 < D) :
    d ≤ above L D y ↔ d ≤ D ∧ (d-1)*D ≤ y ∧ y+d < L := by
  rw [above,le_min_iff,le_min_iff]
  have hh : d-1 ≤ y/D ↔ (d-1)*D ≤ y := Nat.le_div_iff_mul_le hD
  omega

theorem adjacency (hD : 0 < D) (hx : x < y) (hy : y < L) :
    y-x ≤ above L D x ↔ y-x ≤ below D y := by
  rw [above_spec (by omega) hD,below_spec,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  omega

theorem slot_bounds (L D y : ℕ) :
    below D y ≤ D ∧ below D y ≤ y ∧
    above L D y ≤ D ∧ above L D y ≤ L-1-y ∧ above L D y ≤ below D y+1 := by
  have hn := (below_spec (y:=y) (D:=D)).mp le_rfl
  have hn' : below D y ≤ y := by
    by_cases h : below D y = 0
    · omega
    have := Nat.mul_le_mul_right D (show 1 ≤ below D y by omega)
    rw [Nat.one_mul] at this
    rw [Nat.mul_add,Nat.mul_one] at hn
    omega
  by_cases hD : 0 < D
  · by_cases hp : 0 < above L D y
    · have h := (above_spec hp hD).mp le_rfl
      have hh : above L D y-1 ≤ below D y := by
        rw [below_spec,Nat.mul_add,Nat.mul_one]
        omega
      omega
    omega
  simp [above,show D=0 by omega,below]

def neighbor (y : Fin L) (i : Slot D) :=
  y.val - (below D y.val-i.val) + (above L D y.val-(2*D-i.val))

theorem neighbor_lt (y : Fin L) (i : Slot D) : neighbor y i < L := by
  have := slot_bounds L D y.val
  unfold neighbor
  omega

theorem neighbor_gap {i j : Slot D} {K : ℕ} (h : j.val ≤ i.val+K) (y : Fin L) :
    neighbor y j ≤ neighbor y i+K := by
  have := slot_bounds L D y.val
  unfold neighbor
  omega

theorem opposite (y : Fin L) (i : Slot D) :
    neighbor y i.rev + neighbor y i ≤ 2*y.val+1 := by
  have := slot_bounds L D y.val
  simp only [neighbor,Fin.val_rev]
  omega

theorem middle_neighbors {y : Fin L} (hD : 0 < D) (hy : D*D ≤ y.val)
    (hu : y.val+D < L) (i : Slot D) : neighbor y i + D = y.val+i.val := by
  have h₁ : D ≤ below D y.val := by
    rw [below_spec,Nat.mul_add,Nat.mul_one]
    omega
  have h₂ : D ≤ above L D y.val := by
    rw [above_spec hD hD,Nat.sub_mul,Nat.one_mul]
    omega
  have := slot_bounds L D y.val
  unfold neighbor
  omega

end ConvexLarge
