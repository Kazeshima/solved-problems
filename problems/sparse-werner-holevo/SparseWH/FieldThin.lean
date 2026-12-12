import SparseWH.FieldDraw

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Field

open Ports

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem near {f : X × Bool → ℂ} {i : X} {d : Bool} (x : Bool)
    (h : ∀ j y, f (j,y) ≠ 0 → j=i ∧ (d=true ∨ y=x)) :
    width f ≤ if d then 2 else 1 := by
  cases d
  · rw [if_neg Bool.false_ne_true]
    apply sparse_single (i,x)
    rintro ⟨j,y⟩ hne
    by_contra hn
    obtain ⟨rfl,h'⟩ := h j y hn
    exact hne (Prod.ext rfl (h'.resolve_left Bool.false_ne_true))
  rw [if_pos rfl,width,Fintype.sum_prod_type,sum_eq_single i]
  · rw [Fintype.sum_bool]
    split_ifs <;> omega
  · intro j _ hj
    refine sum_eq_zero fun y _ => if_neg ?_
    exact fun hn => hj (h j y hn).1
  simp

variable (P : Network X)

/-- At a coordinate-basis site only one direction contributes. -/
theorem coordinate (a : X × Bool) (t : Bool) (hd : dense P a.1 = false) :
    width (fun b => (chart P a b).amp t) ≤ 2 := by
  by_cases hx : a.2=t
  · refine near (i := P.turn a.1) (d := true) false ?_
    intro j y h
    refine ⟨?_,Or.inl rfl⟩
    by_contra hj
    simp [chart,Ne.symm hj,arrow,Axis.paint,hd,Axis.v,hx,Slot.empty] at h
    split at h <;> simp_all
  refine near (i := P.turn.symm a.1) (d := true) false ?_
  intro j y h
  refine ⟨?_,Or.inl rfl⟩
  by_contra hj
  have he : P.turn j ≠ a.1 := mt P.turn.eq_symm_apply.mpr hj
  simp [chart,he,arrow,Axis.paint,hd,Axis.u,hx,Slot.empty] at h
  split at h <;> simp_all

theorem from_left (a : X × Bool) (t : Bool) :
    width (fun b : X × Bool => if P.turn b.1=a.1 then (arrow P b a).amp t else 0) ≤
      if dense P (P.turn.symm a.1) then 2 else 1 := by
  apply near (i := P.turn.symm a.1) t
  intro j y h
  split at h
  · rename_i he
    have hj := P.turn.eq_symm_apply.mpr he
    refine ⟨hj,?_⟩
    rw [← hj]
    by_cases h' : dense P j = true
    · exact Or.inl h'
    by_contra hn
    simp [arrow,Axis.paint,Axis.u,h',show y ≠ t from mt Or.inr hn] at h
  exact (h rfl).elim

theorem from_right (a : X × Bool) (t : Bool) :
    width (fun b : X × Bool => if P.turn a.1=b.1 then (arrow P a b).amp t else 0) ≤
      if dense P (P.turn a.1) then 2 else 1 := by
  apply near (i := P.turn a.1) (!t)
  intro j y h
  split at h
  · rename_i he
    change P.turn a.1 = j at he
    subst j
    refine ⟨rfl,?_⟩
    by_cases h' : dense P (P.turn a.1) = true
    · exact Or.inl h'
    by_contra hn
    have hy : y = t := by
      have := mt Or.inr hn
      cases y <;> cases t <;> simp_all
    simp [arrow,Axis.paint,Axis.v,h',hy] at h
  exact (h rfl).elim

theorem thin (h : spaced P) : Thin 3 (chart P) := by
  intro t a
  by_cases hd : dense P a.1 = false
  · exact (coordinate P a t hd).trans (by decide)
  have he : (fun b => (chart P a b).amp t) =
      (fun b : X × Bool => if P.turn b.1=a.1 then (arrow P b a).amp t else 0) +
      (fun b : X × Bool => if P.turn a.1=b.1 then (arrow P a b).amp t else 0) := by
    funext b
    by_cases h' : P.turn a.1 = b.1
    · simp [chart,h',P.no_back h']
    simp [chart,h']
    split <;> rfl
  rw [he]
  refine le_trans (width_add _ _) (le_trans (Nat.add_le_add (from_left P a t) (from_right P a t)) ?_)
  have hv := h (P.turn.symm a.1)
  simp only [Equiv.apply_symm_apply,Bool.and_eq_true] at hv
  split_ifs <;> first | decide | simp_all

end Field

end SparseWH
