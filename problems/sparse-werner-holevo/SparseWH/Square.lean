import SparseWH.Single

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Blocks

open Loops.Square

def cross (a b : X) := a.1 ≠ b.1

theorem active (a b : X) : N a b ≠ 0 ↔ cross a b := by
  by_cases h : a.1=b.1
  · simp [cross,N,h]
  rw [N,if_neg h]
  exact iff_of_true (by split <;> simp [d_ne]) h

theorem distinct {a b : X} (h : N a b ≠ 0) : a ≠ b :=
  fun e => (active _ _).mp h (congrArg Prod.fst e)

def square : Light X where
  M := N
  freq := index
  symm := hGood.symm
  swap := by
    intro a b
    by_cases h : a=b
    · subst b
      rfl
    simp [index,h,Ne.symm h,Nat.add_comm]
  gram := by
    intro z hz a c
    rw [← (hGood.gauge (fun x => z^shift x) (fun _ => hz.pow _)).gram]
    refine sum_congr rfl fun b _ => ?_
    exact congrArg₂ (fun u v : ℂ => u * conj v) (off a b z) (off c b z)
  bound := fun a b ha => index_bound _ _ (Or.inr ((active a b).mp ha))
  weight := by
    intro a b ha
    rw [pick_no (distinct ha),N,if_neg ((active _ _).mp ha)]
    split <;> norm_num [abs_d]
  inject := by
    intro a b c e ha hc hf
    exact Loops.Square.unique _ _ _ _ (Or.inr ((active _ _).mp ha))
      (Or.inr ((active _ _).mp hc)) hf (iff_of_false (distinct ha) (distinct hc))
  sparse := by
    rintro ⟨(_|_),x⟩ <;>
      simp only [width, Fintype.sum_prod_type, Fintype.sum_bool, active,cross] <;> decide

theorem single : Single cross := ⟨square,fun a b => (active a b).mpr⟩

abbrev Class (H C : Type) := H ⊕ C × X

def shape (H C : Type) : Class H C → Class H C → Prop :=
  disjoint (@Eq H) (copies C cross)

theorem class_single (H C : Type) [Fintype H] [Fintype C] : Single (shape H C) :=
  (Single.singles H).join (single.many C)

end Blocks

end SparseWH
