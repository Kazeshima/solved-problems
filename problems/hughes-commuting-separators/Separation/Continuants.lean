import Separation.Matrix

/-!
# Powers as linear combinations of T and the identity

The coefficients of consecutive powers obey a determinant-one
recurrence. This gives a nonzero minor for any two positive powers.
-/

namespace Hughes.Separation.M

def power (T : M) : Nat → M
  | 0 => 1
  | n+1 => T * power T n

def coef (t : Int) : Nat → Int × Int
  | 0 => (0,-1)
  | n+1 => (t * (coef t n).1 - (coef t n).2, (coef t n).1)

theorem power_linear {T : M} (h : T.det=1) (n : Nat) :
    power T n = (scale (coef T.tr n).1 T).sub (scale (coef T.tr n).2 1) := by
  induction n with
  | zero => apply ext <;> simp [power,coef,sub,scale]
  | succ n ih =>
    rw [power,ih,coef]
    generalize (coef T.tr n).1 = u
    generalize (coef T.tr n).2 = v
    calc
      _ = (scale (T.tr*u-v) T).sub (scale (u*T.det) 1) := by
        apply ext <;> simp [tr,det,scale,sub] <;> ring
      _ = _ := by rw [h,mul_one]

theorem power_det {T : M} (h : T.det=1) (n : Nat) : (power T n).det=1 := by
  induction n with
  | zero => exact det_unit
  | succ n ih => rw [power,det_mul,h,ih,mul_one]

theorem coef_positive {t : Int} (ht : 2 < t) (n : Nat) (hn : 0 < n) :
    0 < (coef t n).1 := by
  have hh : ∀ i, 0 ≤ (coef t i).1 ∧ (coef t i).2 < (coef t i).1 := by
    intro i
    induction i with
    | zero => simp [coef]
    | succ i ih =>
      have hf := Int.mul_le_mul_of_nonneg_right (by omega : 2≤t) ih.1
      rw [coef]
      simp only [Int.two_mul] at hf
      exact ⟨by dsimp; omega, by dsimp; omega⟩
  cases n with
  | zero => omega
  | succ n =>
    have h := (hh (n+1)).2
    have := (hh n).1
    rw [coef] at h ⊢
    dsimp at h ⊢
    omega

theorem coef_minor (t : Int) (i j : Nat) :
    (coef t i).1*(coef t (i+j)).2 - (coef t i).2*(coef t (i+j)).1 =
      (coef t j).1 := by
  induction i with
  | zero => simp [coef]
  | succ i ih =>
    rw [Nat.succ_add,coef,coef]
    conv => rhs; rw [←ih]
    dsimp
    ring

end Hughes.Separation.M
