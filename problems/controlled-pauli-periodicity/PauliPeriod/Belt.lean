import PauliPeriod.Selector

/-! A shorter switched array, using two complementary half-steps
of a linear shift. Each selector setting has order at most four. -/

namespace PauliPeriod

variable {V : Type} [AddCommGroup V] [Module Bit V]
variable (R : V →ₗ[Bit] V)

def halves (c : Bit) (b : V × V) : V × V :=
  (c • R b.2, (1+c) • b.1)

theorem half_fourth : selectGate (halves R) ^ 4 = 1 := by
  ext ⟨k,⟨a,b⟩,⟨c,d⟩⟩ : 1
  rw [select_pow]
  rcases bit_cases k with rfl | rfl <;>
    simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      pair_apply, halves, Prod.mk_add_mk, cancel, add_zero, one_smul,
      zero_smul, twice_right]

theorem half_second (w : V) :
    ((selectGate (halves R) ^ 2) (0,(0,0),(w,0))).2.1.2 = w := by
  simp [sq, select_apply, pair_apply, halves]

theorem half_nonconstant [Nontrivial V] :
    ¬ ∃ d, ∀ x, (selectGate (halves R) ^ 2) x = x + d := by
  rintro ⟨d,h⟩
  have t (w : V) := half_second R w
  simp only [h, Prod.fst_add, Prod.snd_add, zero_add] at t
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact hv ((t v).symm.trans (t 0))

abbrev Line (m : ℕ) := Fin (m+1) → Bit

variable {m : ℕ}

def conveyor (m : ℕ) : Line m →ₗ[Bit] Line m where
  toFun x i := if h : i.val = 0 then 0 else x ⟨i.val-1, by omega⟩
  map_add' x y := by funext i; by_cases h : i.val = 0 <;>
    simp only [h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, add_zero, smul_zero, RingHom.id_apply]
  map_smul' c x := by funext i; by_cases h : i.val = 0 <;>
    simp only [h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, add_zero, smul_zero, RingHom.id_apply]

theorem conveyor_zero (x : Line m) : conveyor m x 0 = 0 := rfl

theorem conveyor_succ (x : Line m) (i : ℕ) (h : i+1 ≤ m) :
    conveyor m x ⟨i+1,by omega⟩ = x ⟨i,by omega⟩ := by
  simp [conveyor]

def belt (m t : ℕ) : Line m × Line m :=
  ((orbit (halves (conveyor m)) 1 0 (1,0) t).2.1,
   (orbit (halves (conveyor m)) 1 0 (1,0) t).1.2)

theorem belt_left (m t : ℕ) :
    (belt m (t+1)).2 = (belt m t).2 + (belt m t).1 := by
  unfold belt
  rw [left_step]
  simp [halves]

theorem belt_right (m t : ℕ) :
    (belt m (t+1)).1 = (belt m t).1 + conveyor m (belt m (t+1)).2 := by
  unfold belt
  rw [right_step]
  simp [halves]

theorem belt_head (m t : ℕ) : (belt m t).1 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [belt_right, Pi.add_apply, conveyor_zero, ih, add_zero]

end PauliPeriod
