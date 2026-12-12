import SparseWH.Promote

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

namespace Fabric

variable {I : Type} [Fintype I] (P : Full I)

def dual (a : I × Fin 2) (t : Bool) :=
  promote P a.1 (.inl (a.2,t)) (seed.dual a.2 t)
def plain (a : I × Fin 2) :=
  promote P a.1 (.inr a.2) (seed.plain a.2)
def last (I : Type) [Fintype I] (t : Bool) := (seed.last t).many I

def cover (x y : X ⊕ Here I) :=
  (∃ i t, (dual P i t).see true x y) ∨ (∃ i, (plain P i).see false x y) ∨
    ∃ t, (last I t).cap.see true x y

theorem internal (i : I) (x y : X ⊕ Patch) : cover P (embed i x) (embed i y) := by
  rcases seed.cover x y with ⟨a,t,h⟩|⟨a,h⟩|⟨t,h⟩
  · exact Or.inl ⟨(i,a),t,promote_inside P i _ _ _ _ _ h⟩
  · exact Or.inr (Or.inl ⟨(i,a),promote_inside P i _ _ _ _ _ h⟩)
  refine Or.inr (Or.inr ⟨t,?_⟩)
  cases x <;> cases y
  · exact h
  · exact False.elim h
  · exact False.elim h
  exact (seed.last t).many_see i _ _ h

theorem between (i j : I) (hi : i≠j) (x y : Six) (u v : Bool) :
    cover P (.inr (i,x,u)) (.inr (j,y,v)) := by
  obtain ⟨⟨k,s⟩,he⟩ := P.meet (i,x) (j,y) hi
  have hn : i≠k := by
    intro h
    have hh := ((P.fixed (k,s) (i,x)).mpr h).symm.trans he
    exact hi (congrArg (Prod.fst : Rooms I → I) hh)
  have ho : j≠k := by
    have hh := P.moves (k,s) (i,x) hn
    rw [he] at hh
    exact hh
  obtain ⟨r,rfl⟩ := slot.surjective s
  rcases r with ⟨a,t⟩|b
  · refine Or.inl ⟨(k,a),t,?_⟩
    exact promote_outside P k _ _ _ _ _ _ _ _ _ hn ho he
  refine Or.inr (Or.inl ⟨(k,b),?_⟩)
  exact promote_outside P k _ _ _ _ _ _ _ _ _ hn ho he

def loom : Loom (Here I) (I × Fin 2) (I × Fin 2) where
  dual := dual P
  plain := plain P
  last := last I
  agree a := promote_twins P a.1 (seed.agree a.2) a.2
  cover := by
    rintro (a|⟨i,x,u⟩) (b|⟨j,y,v⟩)
    · exact Or.inr (Or.inr ⟨false,Or.inl rfl⟩)
    · exact internal P j (.inl a) (.inr (y,v))
    · exact internal P i (.inr (x,u)) (.inl b)
    by_cases h : i=j
    · subst j
      exact internal P i (.inr (x,u)) (.inr (y,v))
    exact between P i j h x y u v

end Fabric

end Triad

end SparseWH
