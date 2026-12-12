import PauliPeriod.Drives

/-! Only the last wire changes after half the full period. -/

namespace PauliPeriod

def lastWire (m : ℕ) : Wire m := .inr (.inl (Fin.last m))
def tick (m : ℕ) : Reg m := fun i => if i = lastWire m then 1 else 0
def clock (m r : ℕ) := 2^(r+height m+m)

variable {m r δ : ℕ}

theorem tick_ne (m : ℕ) : tick m ≠ 0 := by
  intro h
  have t := congrFun h (lastWire m)
  simp [tick] at t

theorem summit_le (m : ℕ) {j : ℕ} (h : j ≤ m) : summit m j ≤ summit m m :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h _)

theorem summit_lt (m : ℕ) {j : ℕ} (h : j < m) : summit m j < summit m m :=
  Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_left h _)

theorem scaled_lt {j : ℕ} (h : j < summit m m) :
    2^r*j < 2^(r+height m+m) := by
  rw [Nat.add_assoc, pow_add]
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

namespace Drives
variable {x : ℕ → Reg m} (h : Drives r δ x)
include h

theorem lower (i : Wire m) (l : i ≠ lastWire m) (t : ℕ) :
    x (t+clock m r) i = x t i := by
  rcases i with i | i | i
  · have g := h.z_degree (i.val+1) i.isLt
    simp only [z_succ (l := i.isLt)] at g
    exact g.period (scaled_lt (by have := floor_le m m; omega)) t
  · have e : i.val ≠ m := fun a => l (by rw [show i = Fin.last m from Fin.ext a]; rfl)
    exact (h.p_degree i).period (scaled_lt (summit_lt _ (by omega))) t
  have le : i.val+1 ≤ m := i.isLt
  have g := h.a_degree _ le
  simp only [a_succ (l := i.isLt)] at g
  exact g.period (scaled_lt ((slope_lt le).trans_le (summit_le m le))) t

theorem moves (t : ℕ) : x (t+clock m r) = x t + tick m := by
  funext i
  simp only [Pi.add_apply, tick]
  split
  next e =>
    subst i
    exact add_right_cancel ((h.last_degree.flip t).trans
      (show x t (lastWire m)+1+x t (lastWire m) = 1 by
        rw [add_right_comm, cancel, zero_add]).symm)
  next l => rw [h.lower _ l, add_zero]

end Drives
end PauliPeriod
