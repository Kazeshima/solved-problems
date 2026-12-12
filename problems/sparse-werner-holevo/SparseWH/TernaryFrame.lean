import SparseWH.Deck
import SparseWH.Tone
import WernerHolevo

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

open Rounds

abbrev Factor (I : Type) := Frame (Prod.fst : Points I → I)

def odd (t : ℕ) : Factor (Z t) :=
  frame (odd_schedule t) (fun _ =>
    (Pairing.cycle (by decide : 4%2=0)).join (Pairing.quad _))

def evenColor (t : ℕ) : Factor (Rounds.Color t) :=
  frame (even_schedule (t:=t) (fun _ => none)) (by
    intro i
    cases i with
    | none =>
      exact (Pairing.cycle (show Length t % 2=0 by unfold Length;omega)).join
        (Pairing.empty _)
    | some i =>
      exact (Pairing.cycle (by decide : 6%2=0)).join (Pairing.quad _))

abbrev Six := Bool × X
abbrev Rooms (I : Type) := I × Six

def turn3 (x y : X) := x-y

theorem turn_inv : ∀ x y, turn3 x (turn3 x y) = y := by decide +kernel
theorem turn_hit : ∀ x y, ∃ t, turn3 t x = y := by decide +kernel

variable {I : Type} (P : Factor I)

def strip (a : Rooms I) : Points I := (a.1,a.2.1)

def cross (q x : Rooms I) : Rooms I :=
  let y := P.mate (strip q) (strip x)
  (y.1,y.2,if x.1=q.1 then x.2.2 else turn3 q.2.2 x.2.2)

theorem cross_base (q x : Rooms I) : strip (cross P q x) = P.mate (strip q) (strip x) := rfl

def expand : Frame (Prod.fst : Rooms I → I) where
  mate := cross P
  inv := by
    intro q x
    have hh : (P.mate (strip q) (strip x)).1=q.1 ↔ x.1=q.1 := by
      rw [← show (strip q).1=q.1 by rfl,← show (strip x).1=x.1 by rfl]
      rw [← P.fixed,← P.fixed,P.inv]
      exact eq_comm
    apply Prod.ext
    · change (P.mate (strip q) (strip (cross P q x))).1=x.1
      rw [cross_base,P.inv]
      rfl
    apply Prod.ext
    · change (P.mate (strip q) (strip (cross P q x))).2=x.2.1
      rw [cross_base,P.inv]
      rfl
    change (if (P.mate (strip q) (strip x)).1=q.1 then _ else _) = _
    by_cases h : x.1=q.1 <;> simp [cross,hh,h,turn_inv]
  fixed := by
    intro q x
    constructor
    · intro he
      have hh := congrArg strip he
      rw [cross_base] at hh
      exact (P.fixed _ _).mp hh
    intro he
    have hm := (P.fixed (strip q) (strip x)).mpr he
    change x.1=q.1 at he
    simp only [cross,hm,if_pos he]
    rfl
  meet := by
    intro x y he
    obtain ⟨q,hq⟩ := P.meet (strip x) (strip y) he
    obtain ⟨t,ht⟩ := turn_hit x.2.2 y.2.2
    have hn : x.1 ≠ q.1 := fun h =>
      he (congrArg (Prod.fst : Points I → I) (((P.fixed q (strip x)).mpr h).symm.trans hq))
    refine ⟨(q.1,q.2,t),?_⟩
    change ((P.mate q (strip x)).1,(P.mate q (strip x)).2,
      if x.1=q.1 then x.2.2 else turn3 t x.2.2) = y
    rw [hq,if_neg hn,ht]
    rfl

end Triad

end SparseWH
