import SparseWH.Drawing
import SparseWH.Axes

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Bow

open Loops

abbrev X := Route.Core

def E : X → X → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (b,_), some (c,_) => b=c

def index : X → ℕ
  | none => 3
  | some (_,x) => x.toNat

def core (t : Bool) : Mat X
  | none, none => 0
  | none, some (b,_) => if t=b then halfRoot else 0
  | some (b,_), none => if t=b then halfRoot else 0
  | some (b,x), some (c,y) => if b=c then pairAmp b (x==y) t else 0

theorem symm (t : Bool) (a b) : core t a b = core t b a := by
  rcases a with _|⟨d,x⟩ <;> rcases b with _|⟨c,y⟩ <;> try rfl
  by_cases h : d=c
  · subst c
    cases x <;> cases y <;> rfl
  simp [core,h,Ne.symm h]

def tip (b t : Bool) := if t=b then halfRoot else 0

theorem arm (b t x y : Bool) :
    tip b t * conj (tip b t) +
      (∑ z, pairAmp b (x==z) t * conj (pairAmp b (y==z) t)) = pick (x=y) := by
  by_cases ht : t=b
  · subst t
    cases x <;> cases y <;> norm_num [tip,pairAmp,Fintype.sum_bool,pick,map_ofNat]
  cases x <;> cases y <;>
    simp only [tip,ht,↓reduceIte,Fintype.sum_bool,pairAmp,Bool.false_eq_true,
      Bool.true_eq_false, zero_mul, zero_add,pick] <;> cases b <;>
    norm_num [map_ofNat] <;> ring_nf <;> norm_num [imSqrt_sq]

theorem gram (t : Bool) (a c) :
    ∑ b, core t a b * conj (core t c b) = pick (a=c) := by
  rcases a with _|⟨u,x⟩ <;> rcases c with _|⟨v,y⟩ <;>
    rw [Fintype.sum_option,Fintype.sum_prod_type]
  · cases t <;> norm_num [core,Fintype.sum_bool]
  · rw [pick_no (by simp : (none:X) ≠ some (v,y)),sum_eq_single v]
    · by_cases ht : t=v
      · subst t
        cases y <;> norm_num [core,Fintype.sum_bool,pairAmp,map_ofNat,pick]
      simp [core,ht]
    · intro w _ hw
      simp [core,Ne.symm hw]
    simp
  · rw [pick_no (by simp : (some (u,x):X) ≠ none),sum_eq_single u]
    · by_cases ht : t=u
      · subst t
        cases x <;> norm_num [core,Fintype.sum_bool,pairAmp,map_ofNat,pick]
      simp [core,ht]
    · intro w _ hw
      simp [core,Ne.symm hw]
    simp
  rw [sum_eq_single u]
  · by_cases h : u=v
    · subst v
      simpa only [core, ↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and,tip] using arm u t x y
    by_cases ht : t=u
    · subst u
      simp [core,h,Ne.symm h]
    simp [core,h,ht,Ne.symm h]
  · intro w _ hw
    simp [core,Ne.symm hw]
  simp

theorem good (t : Bool) : Good (core t) := ⟨symm t,gram t⟩

def chart (f : ℕ) (a b : X) : Slot := ⟨f+index a+index b,fun t => core t a b⟩

theorem symmetric (f a b) : chart f a b = chart f b a := by
  simp only [chart,symm (a := a) (b := b),Nat.add_right_comm f (index a) (index b)]

theorem gauge (f t z) (hz : UnitPhase z) (a c : X) :
    ∑ b, (chart f a b).atPhase t z * conj ((chart f c b).atPhase t z) = pick (a=c) := by
  let g (a : X) := z^index a
  rw [← ((good t).gauge g (fun _ => hz.pow _)).gram]
  refine sum_congr rfl fun b _ => ?_
  have he (x : X) : (chart f x b).atPhase t z = core t x b * g x * g b * z^f := by
    simp [chart, Slot.atPhase, g, pow_add]
    ring
  rw [he,he,(hz.pow f).scale]

theorem thin (f : ℕ) : Thin 3 (chart f) := by
  rintro (_|_) (_|⟨(_|_),(_|_)⟩) <;>
    simp [width,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,chart,core] <;>
    split_ifs <;> omega

end Bow

end SparseWH
