import SparseWH.Bow

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Bow

open Loops

abbrev Key := Bool × Fin 5

def endpoint (b x : Bool) : X := some (b,x)

def ends (b : Bool) : Fin 5 → X × X :=
  ![(endpoint b false,endpoint b false),(endpoint b false,endpoint b true),
    (endpoint b true,endpoint b true),(none,endpoint b false),(none,endpoint b true)]

def edge (k : Key) := ends k.1 k.2

def labels (f : ℕ) (k : Key) : Tag :=
  ⟨f+k.2.val, if k.2.val < 3 then .wing k.1 (k.2 != 1) else .solo k.1⟩

theorem spoke (f : ℕ) (b x : Bool) :
    (labels f (b,if x then ⟨4,by decide⟩ else ⟨3,by decide⟩)).fits (chart f none (some (b,x))) ∧
    2 * (chart f none (some (b,x))).inner (chart f none (some (b,x))) = 1 := by
  cases b <;> cases x <;>
    norm_num [labels,Tag.fits,chart,index,Ink.fits,core,Slot.inner,Fintype.sum_bool,Nat.add_assoc]

theorem wing (f : ℕ) (b x y : Bool) :
    ∃ k, Same (endpoint b x) (endpoint b y) (edge k).1 (edge k).2 ∧
      (labels f k).fits (chart f (endpoint b x) (endpoint b y)) ∧
      2 * (chart f (endpoint b x) (endpoint b y)).inner
        (chart f (endpoint b x) (endpoint b y)) = 1 + pick (x=y) := by
  refine ⟨(b,⟨x.toNat + y.toNat,by cases x <;> cases y <;> decide⟩),?_,?_,?_⟩
  · cases x <;> cases y <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · cases x <;> cases y <;>
      exact ⟨by simp [labels,chart,endpoint,index,Nat.add_assoc],fun _ => by simp [chart,core,endpoint]⟩
  all_goals cases x <;> cases y <;> cases b <;>
    norm_num [Same,edge,ends,endpoint,labels,chart,index,Ink.fits,Tag.fits,core,pick,
      Slot.inner,Fintype.sum_bool,map_ofNat,Nat.add_assoc,pairAmp]
  all_goals ring_nf; norm_num [imSqrt_sq]

end Bow

end SparseWH
