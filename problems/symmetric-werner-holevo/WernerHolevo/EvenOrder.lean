import WernerHolevo.Matching
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! In even order the standard one-factorization suffices. -/

namespace Matching

abbrev Color (t : ℕ) := ZMod (2*t+1)
abbrev Site (t : ℕ) := Option (Color t)
abbrev Edge (t : ℕ) := Option (Fin t)

variable {t : ℕ}

def toSite (i : Color t) : Edge t × Bool → Site t
  | (none,false) => none
  | (none,true) => some i
  | (some j,false) => some (i-↑(j.val+1))
  | (some j,true) => some (i+↑(j.val+1))

theorem bij (i : Color t) : Function.Bijective (toSite i) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro (_|x)
    · exact ⟨(none,false),rfl⟩
    let j := (x-i).val
    have hj : j < 2*t+1 := ZMod.val_lt _
    have h : x = i + ↑j := by
      unfold j
      rw [ZMod.natCast_zmod_val]
      ring
    by_cases hz : j = 0
    · exact ⟨(none,true),congrArg some (by simpa [hz] using h.symm)⟩
    by_cases hk : j ≤ t
    · refine ⟨(some ⟨j-1,by omega⟩,true),congrArg some ?_⟩
      change i + ↑(j-1+1) = x
      rw [show j-1+1=j by omega,h]
    refine ⟨(some ⟨2*t-j,by omega⟩,false),congrArg some ?_⟩
    change i - ↑(2*t-j+1) = x
    rw [show 2*t-j+1=2*t+1-j by omega,Nat.cast_sub (by omega),
      ZMod.natCast_self,zero_sub,sub_neg_eq_add,h]
  simp [Edge,Site,Color,ZMod.card]
  omega

def iso (i : Color t) := Equiv.ofBijective (toSite i) (bij i)

theorem opposite (x y : Color t) (h : x ≠ y) :
    ∃ i : Color t, ∃ a, iso i a = some x ∧ iso i (mate a) = some y := by
  let i := (↑(t+1) : Color t) * (x+y)
  have hh : i+i = x+y := by
    have ht : (↑(t+1) : Color t) + ↑(t+1) = 1 := by
      rw [← Nat.cast_add,show t+1+(t+1) = 2*t+1+1 by omega,Nat.cast_add,ZMod.natCast_self]
      simp
    rw [show i+i = ((↑(t+1) : Color t) + ↑(t+1))*(x+y) from (add_mul _ _ _).symm,ht,one_mul]
  obtain ⟨⟨(_|j),b⟩,hb⟩ := (iso i).surjective (some x)
  · cases b
    · change none = some x at hb
      contradiction
    change some i = some x at hb
    have hi := Option.some.inj hb
    rw [hi] at hh
    exact (h (add_left_cancel hh)).elim
  refine ⟨i,(some j,b),hb,?_⟩
  cases b
  · change some (i-↑(j.val+1)) = some x at hb
    change some (i+↑(j.val+1)) = some y
    apply congrArg some
    linear_combination hh - Option.some.inj hb
  change some (i+↑(j.val+1)) = some x at hb
  change some (i-↑(j.val+1)) = some y
  apply congrArg some
  linear_combination hh - Option.some.inj hb

theorem all_sites (a b : Site t) (h : a ≠ b) :
    ∃ i : Color t, ∃ z, iso i z = a ∧ iso i (mate z) = b := by
  rcases a with _|x <;> rcases b with _|y
  · exact (h rfl).elim
  · exact ⟨y,(none,false),rfl,rfl⟩
  · exact ⟨x,(none,true),rfl,rfl⟩
  exact opposite _ _ (fun he => h (congrArg some he))

theorem all_even (t : ℕ) : Optimal (Site t) := by
  let T (i : Color t) := (unitary (Edge t)).pull (iso i).symm
  apply Table.addDiagonal T (by simp [Site])
  · intro a b hab
    obtain ⟨i,z,rfl,rfl⟩ := all_sites a b hab
    refine ⟨i,?_⟩
    change mate ((iso i).symm (iso i z)) = (iso i).symm (iso i (mate z))
    simp
  simp [Site,Edge,Color,ZMod.card]
  ring

end Matching

theorem even_order {V : Type} [Fintype V] (hn : 0 < Fintype.card V)
    (he : Fintype.card V%2=0) : Optimal V := by
  let t := (Fintype.card V-2)/2
  apply (Matching.all_even t).congr
  exact Fintype.equivOfCardEq (by simp [Matching.Site,Matching.Color,ZMod.card]; omega)

end WernerHolevo
