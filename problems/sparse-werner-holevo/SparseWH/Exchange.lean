import SparseWH.Inflate

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Add one exceptional group by replacing selected pairs with two
    pairs meeting that group. The displaced pairs are restored separately. -/

namespace Exchange

variable {A J : Type} (f : J ↪ A)

abbrev Floor (A J : Type) := (A × Bool) ⊕ (J × Bool)

def act : Floor A J → Floor A J
  | .inl (a,b) =>
      if h : ∃ j, f j=a then .inr (Classical.choose h,b) else .inl (a,!b)
  | .inr (j,b) => .inl (f j,b)

theorem sent (j b) : act f (.inl (f j,b)) = .inr (j,b) := by
  let h : ∃ i, f i=f j := ⟨j,rfl⟩
  rw [act,dif_pos h,f.injective (Classical.choose_spec h)]

theorem invol : Function.Involutive (act f) := by
  rintro (⟨a,b⟩|⟨j,b⟩)
  · by_cases h : ∃ j, f j=a
    · obtain ⟨j,rfl⟩ := h
      rw [sent,act]
    rw [act,dif_neg h,act,dif_neg h,Bool.not_not]
  rw [act,sent]

theorem active (x) : act f x ≠ x := by
  rcases x with ⟨a,b⟩|⟨j,b⟩
  · rw [act]
    split <;> simp
  simp [act]

variable {B : Type}

def keep : B ⊕ Floor A J → B ⊕ Floor A J := Sum.map id (act f)

theorem keep_invol : Function.Involutive (keep (B := B) f) := by
  rintro (b|x)
  · rfl
  simp [keep,invol f x]

theorem keep_fixed (x : B ⊕ Floor A J) :
    keep f x=x ↔ ∃ b, x=.inl b := by
  cases x <;> simp [keep,active]

end Exchange

theorem kit_zero : Kit 0 := by
  have he : IsEmpty (Fin (4*0)) := inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨Light.empty,fun i => Fin.elim0 i,fun a => isEmptyElim a,fun a => isEmptyElim a⟩

end SparseWH
