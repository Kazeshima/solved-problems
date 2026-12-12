import PauliPeriod.Product
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi

/-! A triangular array of binary gates. The three banks are numbered
`z 1, …, z m`, `p 0, …, p m`, and `a 1, …, a m`. The two symbols
`z 0` and `a 0` name existing inputs, so use no additional wires. -/

namespace PauliPeriod

abbrev Wire (m : ℕ) := Fin m ⊕ Fin (m+1) ⊕ Fin m
abbrev Reg (m : ℕ) := Wire m → Bit

def height (m : ℕ) := Nat.clog 2 (m+1)
def summit (m j : ℕ) := 2 ^ (height m+j)
def slope (m j : ℕ) := summit m j - (m+1-j)

variable {m j : ℕ}

theorem floor_le (m j : ℕ) : m+1 ≤ summit m j :=
  (Nat.le_pow_clog (show 1 < 2 by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem start_le (m : ℕ) : slope m 0 ≤ m := by
  by_cases z : m = 0
  · subst m
    simp [slope,summit,height]
  have t := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) (x := m+1) (by omega)
  change 2 ^ (height m).pred < m+1 at t
  have p := floor_le m 0
  unfold slope summit at *
  rw [Nat.add_zero] at p ⊢
  cases h : height m with
  | zero => simp [h] at p ⊢
  | succ k =>
    rw [h] at t
    rw [pow_succ, mul_two]
    simp only [Nat.pred_succ] at t
    omega

theorem summit_succ (m j : ℕ) : summit m (j+1) = summit m j + summit m j := by
  unfold summit
  rw [← Nat.add_assoc, pow_succ, mul_two]

theorem slope_pair (h : j ≤ m) : slope m j + (m-j) + 1 = summit m j := by
  have := floor_le m j
  unfold slope
  omega

theorem slope_lt (h : j ≤ m) : slope m j < summit m j := by
  have := slope_pair h
  omega

theorem slope_succ (h : j ≤ m) : slope m (j+1) = summit m j + slope m j + 1 := by
  unfold slope
  rw [summit_succ]
  have := floor_le m j
  omega

def z (x : Reg m) (i : ℕ) : Bit :=
  if h : 0 < i ∧ i ≤ m then x (.inl ⟨i-1, by omega⟩) else 1

def a (x : Reg m) (i : ℕ) : Bit :=
  if h : 0 < i ∧ i ≤ m then x (.inr (.inr ⟨i-1, by omega⟩)) else z x (slope m 0)

def f (x : Reg m) : Reg m
  | .inl i => z x i.val
  | .inr (.inl i) => a x i.val * z x (m - i.val)
  | .inr (.inr i) => x (.inr (.inl i.castSucc)) * a x i.val

@[simp] theorem z_zero (x : Reg m) : z x 0 = 1 := by simp [z]

@[simp] theorem z_succ (x : Reg m) (l : j < m) :
    z x (j+1) = x (.inl ⟨j,l⟩) := by simp [z,show j+1 ≤ m from l]

@[simp] theorem a_zero (x : Reg m) : a x 0 = z x (slope m 0) := by simp [a]

@[simp] theorem a_succ (x : Reg m) (l : j < m) :
    a x (j+1) = x (.inr (.inr ⟨j,l⟩)) := by simp [a,show j+1 ≤ m from l]

end PauliPeriod
