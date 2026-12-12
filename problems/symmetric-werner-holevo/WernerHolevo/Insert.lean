import WernerHolevo.Schedule

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Cut

variable {X : Type} {k : ℕ} (e : Fin k)

def place (i : Fin k) : Fin (k+1) :=
  ⟨if i.val ≤ e.val then i.val else i.val+1, by split <;> omega⟩

def fresh : Fin (k+1) := ⟨e.val+1,by omega⟩

def insert (f : Fin k → X) (j : Fin (k+1)) : Option X :=
  if h : j.val ≤ e.val then some (f ⟨j.val, by omega⟩)
  else if j.val=e.val+1 then none
  else some (f ⟨j.val-1,by omega⟩)

theorem at_place (f : Fin k → X) (i : Fin k) :
    insert e f (place e i) = some (f i) := by
  by_cases h : i.val ≤ e.val
  · simp [insert,place,h]
  simp [insert,place,h,show i.val ≠ e.val by omega,show ¬i.val+1 ≤ e.val by omega]

theorem at_fresh (f : Fin k → X) : insert e f (fresh e) = none := by
  simp [insert,fresh]

theorem to_fresh : finRotate (k+1) (place e e) = fresh e := by
  apply Fin.ext
  rw [Ports.turn_val]
  simp [place,fresh]

theorem from_fresh : finRotate (k+1) (fresh e) = place e (finRotate k e) := by
  apply Fin.ext
  rw [Ports.turn_val]
  simp only [place, fresh, Ports.turn_val]
  split_ifs <;> omega

theorem turn {i : Fin k} (h : i ≠ e) :
    finRotate (k+1) (place e i) = place e (finRotate k i) := by
  apply Fin.ext
  rw [Ports.turn_val]
  simp only [place, Ports.turn_val]
  split_ifs <;> omega

theorem near_left (f : Fin k → X) : Near (insert e f) none (some (f e)) :=
  ⟨fresh e,place e e,Or.inr (to_fresh e),at_fresh e f,at_place e f e⟩

theorem near_right (f : Fin k → X) :
    Near (insert e f) none (some (f (finRotate k e))) :=
  ⟨fresh e,place e (finRotate k e),Or.inl (from_fresh e),at_fresh e f,at_place e f _⟩

theorem preserve {f : Fin k → X} {x y : X} (h : Near f x y) :
    Same x y (f e) (f (finRotate k e)) ∨ Near (insert e f) (some x) (some y) := by
  obtain ⟨i,j,hij,rfl,rfl⟩ := h
  rcases hij with rfl|rfl
  · by_cases hi : i = e
    · subst i
      exact Or.inl (Or.inl ⟨rfl,rfl⟩)
    exact Or.inr ⟨_,_,Or.inl (turn e hi),at_place _ _ _,at_place _ _ _⟩
  by_cases hj : j = e
  · subst j
    exact Or.inl (Or.inr ⟨rfl,rfl⟩)
  exact Or.inr ⟨_,_,Or.inr (turn e hj),at_place _ _ _,at_place _ _ _⟩

end Cut

end WernerHolevo
