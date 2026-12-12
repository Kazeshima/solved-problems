import LastEntry.Transpose

/-! Each array entry has a high part with unrestricted steps followed
by a low part with no birth and no reward for a leftmost unary step. -/

namespace LastEntry
open PoweredCatalan

def lowN (t : ℕ) (a : Word) := (a.filter (· ≤ t)).length
def highN (t : ℕ) (a : Word) := (a.filter (t < ·)).length

def table (b z y : ℤ) : Col →ₗ[ℤ] Series where
  toFun u := fun t a =>
    power (fast b z y) (highN t a) (power (slow b z) (lowN t a) u) 0
  map_add' u v := by funext t a; simp
  map_smul' c u := by
    funext t a
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

def closedTable (b z y : ℤ) := table b z y (basis 0)

def wanted (b z y : ℤ) : Series := fun t a =>
  power (quiet z y) (lowN t a) (power (fast b z y) (highN t a) (basis 0)) 0

variable (b z y : ℤ) (u : Col) {x t M : ℕ} {a : Word}

theorem table_def (t : ℕ) (a : Word) :
    table b z y u t a =
      power (fast b z y) (highN t a) (power (slow b z) (lowN t a) u) 0 := rfl

theorem numbers (t : ℕ) (a : Word) :
    lowN t a + highN t a = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    by_cases h : x ≤ t
    · simp [lowN,highN,h,not_lt.mpr h] at *
      omega
    · simp [lowN,highN,h,not_le.mp h] at *
      omega

theorem low_cons (h : x ≤ t) (a : Word) :
    lowN t (x::a) = lowN t a + 1 ∧ highN t (x::a) = highN t a := by
  simp [lowN,highN,h,not_lt.mpr h]

theorem no_low (h : above t a) : lowN t a = 0 ∧ highN t a = a.length := by
  have he : a.filter (· ≤ t) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by simp [not_le.mpr (h x hx)])
  have hu : lowN t a = 0 := by simp [lowN,he]
  have hw := numbers t a
  omega

theorem all_low (h : high a ≤ t) : highN t a = 0 := by
  have he : a.filter (t < ·) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by simp [not_lt.mpr (le_trans (le_high hx) h)])
  simp [highN,he]

theorem highest (h : t < x) (a : Word) :
    lowN t (a++[x]) = lowN t a ∧ highN t (a++[x]) = highN t a + 1 := by
  simp [lowN,highN,h,not_le.mpr h]

theorem table_put (h : x ≤ t) (a : Word) :
    table b z y u t (x::a) = table b z y (slow b z u) t a := by
  rw [table_def,table_def,(low_cons h a).1,(low_cons h a).2,power_more]

theorem table_above (h : above t a) :
    table b z y u t a = power (fast b z y) a.length u 0 := by
  rw [table_def,(no_low h).1,(no_low h).2,power_zero]

theorem empty_shift (h : high a ≤ t) :
    table b z y (shift u) t a = 0 := by
  rw [table_def,all_low h,power_zero]
  generalize lowN t a = k
  induction k with
  | zero => rfl
  | succ k ih => rw [power_next,slow_zero,ih,mul_zero]

theorem up_above (h : above t a) :
    up (table b z y u) t a = table b z y (fast b z y u) t a := by
  have ha : above t (a ++ [ceiling t a]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact h x hx
    · rw [List.mem_singleton.mp hx]; exact below _ _
  rw [up,table_above _ _ _ _ ha,List.length_append,List.length_singleton,power_more,
      table_above _ _ _ _ h]

end LastEntry
