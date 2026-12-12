import Dyadic.Classification
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Basic

/-! Counting words over the four branches. -/

namespace Sieve

def dirEquiv : Dir ≃ Bool × Bool where
  toFun
    | .E => (false,false)
    | .N => (false,true)
    | .W => (true,false)
    | .S => (true,true)
  invFun
    | (false,false) => .E
    | (false,true) => .N
    | (true,false) => .W
    | (true,true) => .S
  left_inv d := by cases d <;> rfl
  right_inv a := by obtain ⟨i,j⟩ := a; cases i <;> cases j <;> rfl

instance : Fintype Dir := Fintype.ofEquiv _ dirEquiv.symm

theorem dir_card : Fintype.card Dir = 4 := by
  rw [Fintype.card_congr dirEquiv, Fintype.card_prod, Fintype.card_bool]

theorem range_card {α β : Type} [Fintype α] {f : α → β} (h : Function.Injective f) :
    (Set.range f).ncard = Fintype.card α := by
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ h,
    Set.ncard_univ, Nat.card_eq_fintype_card]

def words (m : ℕ) : Set (List Dir) := {u | u.length = m}
def paths (r : ℕ) : Set (List Dir) := {u | u.length < r}

theorem words_eq (m : ℕ) : words m = Set.range (List.ofFn : (Fin m → Dir) → List Dir) := by
  ext u
  constructor
  · intro hm
    change u.length = m at hm
    subst m
    exact ⟨u.get,List.ofFn_get u⟩
  · rintro ⟨f,rfl⟩
    exact List.length_ofFn

theorem words_finite (m : ℕ) : (words m).Finite := by
  rw [words_eq, ← Set.image_univ]
  exact Set.finite_univ.image _

theorem words_card (m : ℕ) : (words m).ncard = 4^m := by
  rw [words_eq, range_card List.ofFn_injective, Fintype.card_fun, Fintype.card_fin, dir_card]

theorem paths_info (r : ℕ) : (paths r).Finite ∧ 3*(paths r).ncard+1 = 4^r := by
  induction r with
  | zero => simp [paths]
  | succ r ih =>
    have hh : paths (r+1) = paths r ∪ words r := by
      ext u
      change u.length < r+1 ↔ u.length < r ∨ u.length = r
      omega
    have hd : Disjoint (paths r) (words r) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => Nat.ne_of_lt ha hb
    rw [hh]
    refine ⟨ih.1.union (words_finite r), ?_⟩
    rw [Set.ncard_union_eq hd ih.1 (words_finite r), words_card, pow_succ]
    omega

end Sieve
