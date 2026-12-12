import PauliPeriod.Stages
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-! A monomial unitary sends |x⟩ to i^(s x) |p x⟩.
Exponents live in ℤ/4, so the literal four-phase convention is retained. -/

namespace PauliPeriod

abbrev Phase := ZMod 4

@[ext] structure Mon (V : Type) where
  p : Equiv.Perm V
  s : V → Phase

namespace Mon

variable {V : Type}

instance [Finite V] : Finite (Mon V) :=
  Finite.of_injective (fun a : Mon V => (a.p,a.s))
    (fun _ _ e => Mon.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

instance : Group (Mon V) where
  one := ⟨1,fun _ => 0⟩
  mul a b := ⟨a.p*b.p,fun x => a.s (b.p x) + b.s x⟩
  inv a := ⟨a.p⁻¹,fun x => -a.s (a.p⁻¹ x)⟩
  mul_assoc a b c := by
    refine Mon.ext (mul_assoc a.p b.p c.p) ?_
    exact funext (fun x => add_assoc (a.s (b.p (c.p x))) (b.s (c.p x)) (c.s x))
  one_mul a := by
    refine Mon.ext (one_mul a.p) ?_
    exact funext (fun x => zero_add (a.s x))
  mul_one a := by
    refine Mon.ext (mul_one a.p) ?_
    exact funext (fun x => add_zero (a.s x))
  inv_mul_cancel a := by
    refine Mon.ext (inv_mul_cancel a.p) ?_
    funext x
    change -a.s (a.p⁻¹ (a.p x)) + a.s x = 0
    rw [Equiv.Perm.inv_apply_self, neg_add_cancel]

@[simp] theorem one_p : (1 : Mon V).p = 1 := rfl
@[simp] theorem one_s (x : V) : (1 : Mon V).s x = 0 := rfl
@[simp] theorem mul_p (a b : Mon V) : (a*b).p = a.p*b.p := rfl
@[simp] theorem mul_s (a b : Mon V) (x : V) :
    (a*b).s x = a.s (b.p x) + b.s x := rfl
@[simp] theorem inv_p (a : Mon V) : a⁻¹.p = a.p⁻¹ := rfl
@[simp] theorem inv_s (a : Mon V) (x : V) : a⁻¹.s x = -a.s (a.p⁻¹ x) := rfl

theorem pow_p (a : Mon V) (n : ℕ) : (a^n).p = a.p^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_p, ih, pow_succ]

def pure : Equiv.Perm V →* Mon V where
  toFun p := ⟨p,fun _ => 0⟩
  map_one' := rfl
  map_mul' _ _ := Mon.ext rfl (funext fun _ => (add_zero _).symm)

@[simp] theorem pure_p (p : Equiv.Perm V) : (pure p).p = p := rfl
@[simp] theorem pure_s (p : Equiv.Perm V) (x : V) : (pure p).s x = 0 := rfl

theorem pure_injective : Function.Injective (pure (V := V)) :=
  fun _ _ e => congrArg Mon.p e

theorem phase_four (a : Mon V) (h : a.p = 1) : a^4 = 1 := by
  apply Mon.ext
  · rw [pow_p, h, one_pow, one_p]
  funext x
  have e : ∀ z : Phase, z+z+z+z = 0 := by decide
  simp only [pow_succ, pow_zero, mul_s, one_s, h, Equiv.Perm.one_apply,
    zero_add, e]

end Mon
end PauliPeriod
