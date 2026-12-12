import PauliPeriod.Switch

/-! Quadratic shear after a swap, with a binary selector.
Multiplying on the right by a single bit flip alternates the two settings. -/

namespace PauliPeriod

variable {V : Type} [AddCommGroup V] [Module Bit V]

def translate (v : V) : Equiv.Perm V where
  toFun x := x + v
  invFun x := x + v
  left_inv x := twice_right x v
  right_inv x := twice_right x v

theorem translate_apply (v x : V) : translate v x = x + v := rfl

variable (G : Bit → V → V)

def selectGate : Equiv.Perm (Bit × V × V) where
  toFun x := (x.1, pair (G x.1) x.2)
  invFun x := (x.1, (pair (G x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem select_apply (x : Bit × V × V) :
    selectGate G x = (x.1, pair (G x.1) x.2) := rfl

theorem select_pow (c : Bit) (x : V × V) (t : ℕ) :
    (selectGate G ^ t) (c,x) = (c,(pair (G c) ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, select_apply, pair_orbit]

theorem switch_select (F : V → V) : switch F = selectGate (wiring F) := rfl

def alternate := selectGate G * translate (1,0,0)

theorem alt_step (c : Bit) (a b : V) :
    (alternate G ^ 2) (c,a,b) =
      (c, a+G (c+1) b, b+G c (a+G (c+1) b)) := by
  simp only [alternate, sq, Equiv.Perm.mul_apply, translate_apply,
    select_apply, Prod.mk_add_mk, pair_apply, add_zero, cancel₂]

def orbit (c : Bit) (a b : V) (t : ℕ) :=
  (((alternate G ^ 2) ^ t) (c,a,b)).2

variable (c : Bit) (a b : V)

theorem alt_pow (t : ℕ) :
    ((alternate G ^ 2) ^ t) (c,a,b) = (c,orbit G c a b t) := by
  refine Prod.ext ?_ rfl
  change (((alternate G ^ 2) ^ t) (c,a,b)).1 = c
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let p := ((alternate G ^ 2) ^ t) (c,a,b)
    change ((alternate G ^ 2) (p.1,p.2.1,p.2.2)).1 = c
    rw [alt_step]
    exact ih

theorem orbit_zero : orbit G c a b 0 = (a,b) := rfl

theorem left_step (t : ℕ) :
    (orbit G c a b (t+1)).1 =
      (orbit G c a b t).1 + G (c+1) (orbit G c a b t).2 := by
  conv_lhs => unfold orbit
  rw [pow_succ', Equiv.Perm.mul_apply, alt_pow]
  exact congrArg (fun p => p.2.1) (alt_step G c _ _)

theorem right_step (t : ℕ) :
    (orbit G c a b (t+1)).2 =
      (orbit G c a b t).2 + G c (orbit G c a b (t+1)).1 := by
  rw [left_step]
  conv_lhs => unfold orbit
  rw [pow_succ', Equiv.Perm.mul_apply, alt_pow]
  exact congrArg (fun p => p.2.2) (alt_step G c _ _)

end PauliPeriod
