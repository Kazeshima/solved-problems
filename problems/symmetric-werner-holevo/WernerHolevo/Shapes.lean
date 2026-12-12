import WernerHolevo.Residues

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {I : Type}

def square (a b : I) : Fin 4 → Points I :=
  ![(a,false),(b,true),(a,true),(b,false)]

theorem square_left (a b : I) (x : Bool) : ∃ j, square a b j = (a,x) := by
  cases x
  · exact ⟨0,rfl⟩
  exact ⟨2,rfl⟩

theorem square_right (a b : I) (x : Bool) : ∃ j, square a b j = (b,x) := by
  cases x
  · exact ⟨3,rfl⟩
  exact ⟨1,rfl⟩

theorem square_line (a b : I) (x y : Bool) : Near (square a b) (a,x) (b,y) := by
  cases x <;> cases y
  · exact ⟨0,3,Or.inr rfl,rfl,rfl⟩
  · exact ⟨0,1,Or.inl rfl,rfl,rfl⟩
  · exact ⟨2,3,Or.inl rfl,rfl,rfl⟩
  exact ⟨2,1,Or.inr rfl,rfl,rfl⟩

theorem square_hits {a b x y : I} (h : Same x y a b) (u v : Bool) :
    Near (square a b) (x,u) (y,v) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact square_line _ _ _ _
  exact (square_line _ _ _ _).symm

def hex (a b s : I) : Fin 6 → Points I :=
  ![(a,false),(b,false),(s,true),(a,true),(b,true),(s,false)]

theorem hex_sites (a b s x : I) (v : Bool) (h : x = a ∨ x = b ∨ x = s) :
    ∃ j, hex a b s j = (x,v) := by
  rcases h with rfl|rfl|rfl <;> cases v
  · exact ⟨0,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  exact ⟨2,rfl⟩

theorem hex_first (a b s : I) (u : Bool) : Near (hex a b s) (a,u) (b,u) := by
  cases u
  · exact ⟨0,1,Or.inl rfl,rfl,rfl⟩
  exact ⟨3,4,Or.inl rfl,rfl,rfl⟩

theorem hex_second (a b s : I) (u : Bool) : Near (hex a b s) (s,!u) (b,u) := by
  cases u
  · exact ⟨2,1,Or.inr rfl,rfl,rfl⟩
  exact ⟨5,4,Or.inr rfl,rfl,rfl⟩

theorem hex_third (a b s : I) (u : Bool) : Near (hex a b s) (s,u) (a,u) := by
  cases u
  · exact ⟨5,0,Or.inl rfl,rfl,rfl⟩
  exact ⟨2,3,Or.inl rfl,rfl,rfl⟩

end Rounds

end WernerHolevo
