import SmallCoupling.Algebra
import Mathlib.Data.Fintype.Sum

/-! Disjoint inclusions of two cycles with a common cut in the longer one. -/

noncomputable section
namespace SmallCoupling.Cut
variable {m n k : ℕ} [NeZero m] [NeZero n]

def segment (h : n ≤ k) (p : ZMod k) : ZMod n ↪ ZMod k where
  toFun i := p + i.val
  inj' := by
    intro i j e
    have d := congrArg ZMod.val (add_left_cancel e)
    rw [ZMod.val_natCast_of_lt ((i.val_lt).trans_le h),
      ZMod.val_natCast_of_lt ((j.val_lt).trans_le h)] at d
    exact ZMod.val_injective n d

def lhs (m n : ℕ) [NeZero m] [NeZero n] : ZMod m ↪ ZMod (m+n) :=
  segment (Nat.le_add_right _ _) 0

def rhs (m n : ℕ) [NeZero m] [NeZero n] : ZMod n ↪ ZMod (m+n) :=
  segment (Nat.le_add_left _ _) m

theorem separate (i : ZMod m) (j : ZMod n) : lhs m n i ≠ rhs m n j := by
  intro e
  change (0:ZMod (m+n)) + i.val = m + (j.val:ZMod (m+n)) at e
  rw [zero_add, ← Nat.cast_add] at e
  have d := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by have := i.val_lt; omega),
    ZMod.val_natCast_of_lt (Nat.add_lt_add_left j.val_lt m)] at d
  have := i.val_lt
  omega

theorem split_sum {A : Type} [AddCommMonoid A] (f : ZMod (m+n) → A) :
    (∑ i, f i) = (∑ i, f (lhs m n i)) + ∑ j, f (rhs m n j) := by
  let e := Sum.elim (lhs m n) (rhs m n)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_sum, ZMod.card, ZMod.card, ZMod.card]⟩
    rintro (i|i) (j|j) d
    · exact congrArg Sum.inl ((lhs m n).injective d)
    · exact (separate i j d).elim
    · exact (separate j i d.symm).elim
    · exact congrArg Sum.inr ((rhs m n).injective d)
  rw [← Fintype.sum_bijective e he (fun i => f (e i)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

theorem advance (h : n ≤ k) (p : ZMod k) (i : ZMod n) (hi : i ≠ -1) :
    segment h p (i+1) = segment h p i + 1 := by
  have z : i.val + 1 < n := by
    by_contra ht
    have e : i.val + 1 = n := by have := i.val_lt; omega
    apply hi
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one (R := ZMod n), ← Nat.cast_add, e,
      ZMod.natCast_self]
  have z' : (i+1).val = i.val + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
      (ZMod.val_natCast_of_lt z)
  change p + ((i+1).val:ZMod k) = p + i.val + 1
  rw [z', Nat.cast_add, Nat.cast_one, add_assoc]

theorem last_val (n : ℕ) [NeZero n] : (-1:ZMod n).val + 1 = n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [ZMod.val_neg_one]

theorem lhs_last : lhs m n (-1) + 1 = rhs m n 0 := by
  change (0:ZMod (m+n)) + ((-1:ZMod m).val:ZMod (m+n)) + 1 =
    (m:ZMod (m+n)) + (0:ZMod n).val
  rw [zero_add, ZMod.val_zero, Nat.cast_zero, add_zero, ← Nat.cast_one (R := ZMod (m+n)),
    ← Nat.cast_add, last_val]

theorem rhs_last : rhs m n (-1) + 1 = lhs m n 0 := by
  change (m:ZMod (m+n)) + ((-1:ZMod n).val:ZMod (m+n)) + 1 =
    (0:ZMod (m+n)) + (0:ZMod m).val
  rw [add_assoc, ZMod.val_zero, Nat.cast_zero, zero_add, ← Nat.cast_one (R := ZMod (m+n)),
    ← Nat.cast_add, last_val, ← Nat.cast_add, ZMod.natCast_self]

end SmallCoupling.Cut
