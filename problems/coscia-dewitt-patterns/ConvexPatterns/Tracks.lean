import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic paths accelerate from a valley. Each then follows an
arithmetic progression with a private residue in the final band. -/
namespace ConvexPatterns

def stride (r : ℕ) := 16 * (r+1)
def width (r : ℕ) := (stride r + 4) * stride r
def band (r : ℕ) := r * width r
def size (r : ℕ) := band r + stride r
def floorAt (r t : ℕ) := t * width r + 3
def residue (t e : ℕ) := 16*t + 8 + 8*e
def finish (r t e : ℕ) := (r-t) * (stride r + 4) - e

def slot (r t e i : ℕ) : ℕ :=
  if i ≤ stride r then floorAt r t + i*(i+e)
  else t*width r + (i+e)*stride r + residue t e

variable {r t e i : ℕ}

theorem stride_ge (r : ℕ) : 16 ≤ stride r := by unfold stride; omega

theorem floor_mono (r : ℕ) : StrictMono (floorAt r) := by
  intro t u hu
  have hw : 0 < width r := by unfold width stride; positivity
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hu hw) _

theorem residue_bounds (ht : t < r) (he : e ≤ 1) :
    8 ≤ residue t e ∧ residue t e + 16 ≤ stride r := by
  unfold residue stride
  omega

theorem residue_inj (t u e d : ℕ) (he : e ≤ 1) (hd : d ≤ 1)
    (h : residue t e = residue u d) : t = u ∧ e = d := by
  unfold residue at h
  omega

theorem finish_ge (ht : t < r) (he : e ≤ 1) : stride r + 3 ≤ finish r t e := by
  have hh := Nat.mul_le_mul_right (stride r+4) (show 1 ≤ r-t by omega)
  rw [one_mul] at hh
  unfold finish
  omega

theorem end_slot (ht : t < r) (he : e ≤ 1) :
    slot r t e (finish r t e) = band r + residue t e := by
  have hh := finish_ge ht he
  rw [slot,if_neg (by omega)]
  have he' : finish r t e + e = (r-t)*(stride r+4) := by
    unfold finish at *
    omega
  rw [he',mul_assoc,← width,← add_mul,Nat.add_sub_of_le ht.le]
  rfl

theorem end_gap (ht : t < r) (he : e ≤ 1) :
    slot r t e (finish r t e-1) + stride r = slot r t e (finish r t e) := by
  have hh := finish_ge ht he
  rw [slot,if_neg (by omega),slot,if_neg (by omega)]
  have ha : finish r t e + e = (finish r t e-1+e)+1 := by omega
  rw [ha]
  ring

theorem slot_mono (ht : t < r) (he : e ≤ 1) : StrictMono (slot r t e) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hh := stride_ge r
  have hw := residue_bounds ht he
  unfold slot floorAt
  split_ifs with h₁ h₂ h₂
  · nlinarith
  · have eq : i = stride r := by omega
    rw [eq]
    nlinarith
  · omega
  · nlinarith

theorem slot_good (ht : t < r) (he : e ≤ 1) (i : ℕ) :
    slot r t e i + slot r t e (i+2) ≤ 2*slot r t e (i+1) + 3 := by
  have hh := stride_ge r
  obtain ⟨hl,hu⟩ := residue_bounds ht he
  unfold slot floorAt
  split_ifs <;> first | omega | nlinarith

end ConvexPatterns
