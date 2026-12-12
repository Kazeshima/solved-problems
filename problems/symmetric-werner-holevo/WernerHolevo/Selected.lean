import WernerHolevo.Even

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {X I : Type}

theorem touchBoth (R : Route X) (x y : X) (h : Near R.path x y) :
    ∃ i : Fin R.k, R.touched i x ∧ R.touched i y := by
  obtain ⟨i,j,hij,rfl,rfl⟩ := h
  rcases hij with rfl|rfl
  · exact ⟨i,Or.inl rfl,Or.inr rfl⟩
  exact ⟨j,Or.inr rfl,Or.inl rfl⟩

theorem prepared (R : I → Route (Points I)) (S : I → Points I × Points I)
    (h : ∀ i, Near (R i).path (S i).1 (S i).2)
    (covers : ∀ x, ∃ i, (S i).1 = x ∨ (S i).2 = x) : ∃ e, Rainbow R e := by
  choose e he using fun i => touchBoth (R i) _ _ (h i)
  refine ⟨e,?_⟩
  intro x
  obtain ⟨i,rfl|rfl⟩ := covers x
  · exact ⟨i,(he i).1⟩
  exact ⟨i,(he i).2⟩

variable {t : ℕ}

def pivot (ht : 0 < t) (i : Z t) : Option (Fin t) :=
  if i.val = 2*t+1 then some ⟨0,ht⟩ else none

/-- One edge in every finite row. The exceptional row takes its edge from a square. -/
def selected (i : Z t) : Spot t × Spot t :=
  if i.val = 2*t+1 then ((some (↑(2*t) : Z t),false),(some 0,true))
  else if i.val = 2*t+2 then ((none,false),(some i,false))
  else if i.val = 2*t then ((some i,true),(some (i+1),true))
  else if i.val = 2*t-1 then ((none,true),(some i,true))
  else ((some i,parity i.val),(some (i+1),parity i.val))

def chosen (t : ℕ) : Color t → Spot t × Spot t
  | none => ((some (↑(2*t+1) : Z t),false),(some (↑(2*t+2) : Z t),true))
  | some c => selected (c-half t)

theorem chosen_color (i : Z t) : chosen t (color i) = selected i := by
  simp [chosen,color]

theorem pivot_edge (ht : 0 < t) (i : Z t) :
    Near (useRow i (pivot ht i)).path (selected i).1 (selected i).2 := by
  unfold selected
  split
  · rename_i h
    let d : Fin t := ⟨0,ht⟩
    have hi : i = ↑(2*t+1) := by rw [← h,ZMod.natCast_zmod_val]
    have h₁ : (rowEven i).first d = (↑(2*t) : Z t) := by
      change i - ↑(0+1 : ℕ) = _
      rw [hi,Nat.cast_add, Nat.cast_one,add_sub_cancel_right]
    have h₂ : (rowEven i).second d = (0 : Z t) := by
      change i + ↑(0+2 : ℕ) = _
      rw [hi,← Nat.cast_add]
      exact ZMod.natCast_self (2*t+3)
    rw [show pivot ht i = some d from if_pos h]
    change Near (four i d) _ _
    unfold four
    rw [h₁,h₂]
    exact square_line _ _ _ _
  rename_i h
  rw [show pivot ht i = none from if_neg h]
  split
  · exact hex_third _ _ _ _
  split
  · exact hex_first _ _ _ _
  split
  · exact hex_third _ _ _ _
  exact hex_first _ _ _ _

theorem chosen_edge (ht : 0 < t) (i : Color t) :
    Near (rows (pivot ht) i).path (chosen t i).1 (chosen t i).2 := by
  cases i with
  | none =>
    let x := (↑(2*t+1) : Z t)
    have h : (↑(2*t+2) : Z t) = x+1 := by
      unfold x
      rw [show 2*t+2=2*t+1+1 by omega,Nat.cast_add,Nat.cast_one]
    rw [chosen,h]
    exact ⟨farAt x false,_,Or.inl rfl,far_at x false,far_next x false⟩
  | some i => exact pivot_edge ht _

end Rounds

end WernerHolevo
