import Mathlib.Algebra.Module.LinearMap.End
import PauliPeriod.Certificates

/-! A binary Jordan block to adjust the periodicity without changing the jump. -/

namespace PauliPeriod

noncomputable section

variable {m : ℕ}

theorem conveyor_pow (m r : ℕ) (x : Line m) (i : Fin (m+1)) :
    (conveyor m ^ r) x i =
      if h : r ≤ i.val then x ⟨i.val-r,by omega⟩ else 0 := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply]
    rcases i with ⟨i,l⟩
    cases i with
    | zero => simp [conveyor]
    | succ i =>
      rw [conveyor_succ _ i (by omega), ih]
      by_cases e : r ≤ i <;> simp [e]

theorem jordan_inj (m : ℕ) :
    Function.Injective (fun x : Line m => x + conveyor m x) := by
  intro x y h
  have t : x+y = conveyor m (x+y) := by
    change x + conveyor m x = y + conveyor m y at h
    rw [map_add]
    apply add_right_cancel (b := conveyor m x)
    rw [add_right_comm x y,h,add_right_comm y,twice,zero_add,
      add_right_comm (conveyor m x),twice,zero_add]
  have e (k : ℕ) : (conveyor m ^ k) (x+y) = x+y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Module.End.mul_apply,ih,← t]
  have z : x+y = 0 := by
    rw [← e (m+1)]
    funext i
    rw [conveyor_pow,dif_neg (Nat.not_le_of_lt i.isLt)]
    rfl
  exact add_right_cancel (z.trans (twice y).symm)

def jordan (m : ℕ) : Equiv.Perm (Line m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (jordan_inj m))

theorem jordan_apply (x : Line m) : jordan m x = x + conveyor m x := rfl

theorem jordan_pow (r : ℕ) (x : Line m) :
    (jordan m ^ (2^r)) x = x + (conveyor m ^ (2^r)) x := by
  induction r generalizing x with
  | zero => rw [pow_zero,pow_one,pow_one,jordan_apply]
  | succ r ih =>
    rw [pow_succ,pow_mul,pow_mul,sq,sq,Equiv.Perm.mul_apply,ih,ih,
      map_add,Module.End.mul_apply,← add_assoc,twice_right]

theorem jordan_order (r : ℕ) : jordan (2^r) ^ (2^(r+1)) = 1 := by
  ext x : 1
  rw [jordan_pow, Equiv.Perm.one_apply]
  funext i
  rw [Pi.add_apply,conveyor_pow,dif_neg (by rw [pow_succ]; have : 0 < 2^r := pow_pos (by decide) _; omega),
    add_zero]

theorem jordan_nonconstant (r : ℕ) :
    ¬ Translation (jordan (2^r) ^ (2^r)) := by
  rintro ⟨t,h⟩
  have e := h 0
  rw [jordan_pow,map_zero,zero_add,zero_add] at e
  subst t
  have g := h 1
  rw [jordan_pow] at g
  have w := congrFun (add_left_cancel g) (Fin.last (2^r))
  rw [conveyor_pow,dif_pos (show 2^r ≤ (Fin.last (2^r)).val from le_rfl)] at w
  exact (one_ne_zero : (1 : Bit) ≠ 0) w

theorem jordan_aff (m : ℕ) : Aff (fun x => jordan m x) :=
  aff_id.add (aff_additive (map_add (conveyor m)))

theorem jordan_tri (m : ℕ) : (beltFlag m).Tri (jordan m) := by
  intro i x y h
  rw [jordan_apply,jordan_apply,Flag.add,Flag.add,
    lower_belt m i x y h, add_right_comm,cancel,zero_add,add_right_comm,cancel,zero_add]

end
end PauliPeriod
