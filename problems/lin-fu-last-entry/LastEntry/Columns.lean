import LastEntry.Derivation
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Pi

/-!
Column operators for histories. The index is the current width minus
one. The difference between the two transfer operators lies on the
diagonal and on the upper off-diagonal.
-/

namespace LastEntry
open Finset

abbrev Col := ℕ → ℤ
abbrev MatrixOp := Col →ₗ[ℤ] Col

def mu (z : ℤ) (i : ℕ) := (i : ℤ) + z
def basis (i : ℕ) : Col := fun j => if i = j then 1 else 0
def tailCol (i : ℕ) : Col := fun j => if i ≤ j then 1 else 0

def shift : MatrixOp where
  toFun u := fun i => Nat.casesOn i (0 : ℤ) u
  map_add' u v := by funext i; cases i <;> simp
  map_smul' c u := by funext i; cases i <;> simp

def phi (b : ℤ) : MatrixOp where
  toFun u := fun i => u i + b * ∑ j ∈ range i, u j
  map_add' u v := by funext i; simp [sum_add_distrib]; ring
  map_smul' c u := by funext i; simp [← mul_sum]; ring

def diag (h : Col) : MatrixOp where
  toFun u := fun i => h i * u i
  map_add' u v := by funext i; simp [mul_add]
  map_smul' c u := by funext i; simp; ring

def slow (b z : ℤ) := (phi b).comp (diag (mu z))

def front : MatrixOp where
  toFun u := fun i => u (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fast (b z y : ℤ) : MatrixOp :=
  slow b z + y • front + (b-1) • diag (fun i => if i = 0 then z else 1)

def quiet (z y : ℤ) : MatrixOp :=
  y • front + diag (shift (mu z))

variable (b z y : ℤ) (u : Col) (i : ℕ)

@[simp] theorem sh_zero : shift u 0 = 0 := rfl
@[simp] theorem sh_succ : shift u (i+1) = u i := rfl

theorem phi_apply : phi b u i = u i + b * ∑ j ∈ range i, u j := rfl

theorem slow_apply :
    slow b z u i = mu z i * u i + b * ∑ j ∈ range i, mu z j * u j := rfl

theorem fast_apply :
    fast b z y u i = slow b z u i + y * u (i+1) +
      (b-1) * ((if i = 0 then z else 1) * u i) := rfl

theorem quiet_apply :
    quiet z y u i = y * u (i+1) + shift (mu z) i * u i := rfl

@[simp] theorem mu_zero : mu z 0 = z := by simp [mu]

theorem mu_succ : mu z (i+1) = mu z i + 1 := by simp [mu]; ring

@[simp] theorem slow_zero : slow b z u 0 = z * u 0 := by simp [slow_apply]

theorem slow_succ :
    slow b z u (i+1) = slow b z u i + mu z (i+1) * u (i+1) +
      (b-1) * mu z i * u i := by
  rw [slow_apply,slow_apply,sum_range_succ]; ring

theorem fast_zero : fast b z y u 0 = y * u 1 + b*z*u 0 := by
  rw [fast_apply,slow_zero,if_pos rfl]; ring

theorem phi_shift : phi b (shift u) = shift (phi b u) := by
  funext k
  cases k with
  | zero => simp [phi_apply]
  | succ k =>
    rw [phi_apply,sh_succ,sh_succ,phi_apply,sum_range_succ']
    simp

theorem shift_diff :
    phi b (shift u) + (b-1) • shift u = phi b u - u := by
  funext k
  cases k with
  | zero => simp [phi_apply]
  | succ k =>
    rw [phi_shift]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sh_succ,phi_apply,sum_range_succ]
    ring

theorem slow_shift :
    slow b z (shift u) = phi b (shift u) + shift (slow b z u) := by
  have hh : diag (mu z) (shift u) = shift u + shift (diag (mu z) u) := by
    funext j
    cases j with
    | zero => simp [diag]
    | succ j =>
      change mu z (j+1) * u j = u j + mu z j * u j
      rw [mu_succ]; ring
  rw [slow,LinearMap.comp_apply,hh,map_add,phi_shift,phi_shift]
  rfl

theorem fast_shift :
    fast b z y (shift u) = shift (slow b z u) + y • u + (phi b u - u) := by
  rw [← shift_diff]
  funext i
  rw [fast_apply,slow_shift,sh_succ]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  by_cases hi : i = 0 <;> simp [hi] <;> ring

theorem diff_slow :
    slow b z u - shift (slow b z u) =
      diag (mu z) u + (b-1) • shift (diag (mu z) u) := by
  funext k
  cases k with
  | zero => simp [diag]
  | succ j =>
    change slow b z u (j+1) - slow b z u j =
      mu z (j+1) * u (j+1) + (b-1) * (mu z j * u j)
    rw [slow_succ]; ring

theorem sh_basis : shift (basis i) = basis (i+1) := by
  funext j; cases j <;> simp [basis]

theorem diag_basis (v : Col) : diag v (basis i) = v i • basis i := by
  funext j
  by_cases hi : i = j <;> simp [hi,diag,basis]

theorem slow_basis :
    slow b z (basis i) = mu z i • (basis i + b • tailCol (i+1)) := by
  rw [slow,LinearMap.comp_apply,diag_basis,map_smul]
  congr 1
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [phi_apply,basis,tailCol,Nat.succ_le_iff]

end LastEntry
