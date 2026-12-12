import PauliPeriod.Pairs

/-! A selector can break either of two consecutive links. Each setting
has order at most eight, independently of the function inside the array. -/

namespace PauliPeriod

abbrev Bank (V : Type) := V × V × V × V
abbrev Box (V : Type) := Bit × Bank V × Bank V

variable {V : Type} [AddCommGroup V] [Module Bit V] (F : V → V)

def wiring (c : Bit) (b : Bank V) : Bank V :=
  ((1+c) • b.2.2.2, F b.1, b.2.1, c • b.2.2.1)

def switch : Equiv.Perm (Box V) where
  toFun x := (x.1, pair (wiring F x.1) x.2)
  invFun x := (x.1, (pair (wiring F x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem switch_apply (x : Box V) :
    switch F x = (x.1, pair (wiring F x.1) x.2) := rfl

theorem switch_pow (c : Bit) (x : Bank V × Bank V) (t : ℕ) :
    (switch F ^ t) (c,x) = (c,(pair (wiring F c) ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, switch_apply, pair_orbit]

theorem bit_cases (c : Bit) : c = 0 ∨ c = 1 :=
  (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c

theorem twice_left (x y : V) : x + (x+y) = y := by rw [← add_assoc, twice, zero_add]

theorem four₀ (a b c d e g h i : V) :
    (pair (wiring F 0) ^ 4) ((a,b,c,d),(e,g,h,i)) =
      ((a,b+F e+F (e+d),c+F (a+i),d), (e,g+F (a+i)+F a,h+F (e+d),i)) := by
  simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    pair_apply, wiring, Prod.mk_add_mk, add_zero, one_smul, zero_smul, twice_right]
  simp only [add_assoc,add_comm,add_left_comm,twice,twice_left,zero_add,add_zero]

theorem four₁ (a b c d e g h i : V) :
    (pair (wiring F 1) ^ 4) ((a,b,c,d),(e,g,h,i)) =
      ((a,b,c+F a,d+(b+F e)),(e,g,h+F e,i+(g+F a))) := by
  simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    pair_apply, wiring, Prod.mk_add_mk, cancel, add_zero, one_smul, zero_smul, twice_right]
  simp only [add_assoc,add_comm,add_left_comm,twice,twice_left,zero_add,add_zero]

theorem switch_eighth : switch F ^ 8 = 1 := by
  ext ⟨k,⟨a,b,c,d⟩,⟨e,g,h,i⟩⟩ : 1
  rw [switch_pow, show 8 = 4+4 by decide, pow_add, Equiv.Perm.mul_apply]
  rcases bit_cases k with rfl | rfl <;>
    simp only [four₀, four₁, Equiv.Perm.one_apply, twice_right]
  simp only [add_assoc,add_comm,add_left_comm,twice,twice_left,zero_add,add_zero]

theorem fourth_delta (w : V) :
    ((switch F ^ 4) (1,(0,0,0,0),(0,w,0,0))).2.2.2.2.2 = w + F 0 := by
  rw [switch_pow, four₁]
  simp

theorem fourth_nonconstant [Nontrivial V] :
    ¬ ∃ d, ∀ x : Box V, (switch F ^ 4) x = x + d := by
  rintro ⟨d,h⟩
  have t (w : V) := fourth_delta F w
  simp only [h, Prod.fst_add, Prod.snd_add, zero_add] at t
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact hv (add_right_cancel ((t v).symm.trans (t 0)))

end PauliPeriod
