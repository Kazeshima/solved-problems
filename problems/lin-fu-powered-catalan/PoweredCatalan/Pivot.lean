import PoweredCatalan.Cut
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The first of the two distribution lemmas for the right-hand component. -/

namespace PoweredCatalan
open Finset

def nonempty (a : Word) : ℕ := if a = [] then 0 else 1

variable {a : Word} {x M : ℕ}

theorem cut_all (ha : Alphabet M (x::a)) (u : ℕ) (f : Test) :
    sumQ M x a u f = sumF M (x::a) u f := by
  by_cases hu : u ≤ M
  · exact cut_eq ha hu f
  · unfold sumQ sumF
    have h1 : ∀ s, ¬ u ≤ qval M x s :=
      fun s h => hu ((le_trans h (min_le_right _ _)).trans (stop_le M s))
    have h2 : ∀ s, ¬ u ≤ stop M s := fun s h => hu (h.trans (stop_le M s))
    simp [atCut,h1,h2]

theorem cut_exact (ha : Alphabet M (x::a)) (u : ℕ) (f : Test) :
    ∑ w ∈ paths 1 a, (if u = qval M x w then f (width 1 w) (adds w+1) (ticks w) else 0) =
    ∑ w ∈ paths 0 (x::a), (if u = stop M w then f (width 0 w) (adds w) (ticks w) else 0) := by
  have hh (v k l b : ℕ) :
      atCut f u v k l b - atCut f (u+1) v k l b =
      if u = v then f k l b else 0 := by
    unfold atCut
    split_ifs <;> omega
  have h := congrArg₂ (fun p q : ℤ => p-q) (cut_all ha u f) (cut_all ha (u+1) f)
  simpa only [sumQ,sumF,← sum_sub_distrib,hh] using h

theorem swap_pivot (ha : Alphabet M a) (f : ℕ → Test) :
    ∑ w ∈ closed a, f (pivot M w) (fan w) (adds w + nonempty a) (ticks w) =
    ∑ w ∈ paths 0 a, f (stop M w) (width 0 w) (adds w) (ticks w + nonempty a) := by
  cases a with
  | nil => simp [paths,closed,Finset.filter_singleton,width,pivot,stop,fan,nonempty]
  | cons x a =>
    rw [closed_cons, sum_image (fun _ _ _ _ h => close_injective x h)]
    have hh := sum_congr (s₁:=range (M+1)) rfl (fun u _ =>
      cut_exact ha u (fun k l d => f u k l (d+1)))
    rw [sum_comm, sum_comm (s:=range (M+1))] at hh
    have g1 (w : Trace) : qval M x w ∈ range (M+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((min_le_right _ _).trans (stop_le M w)))
    have g2 (w : Trace) : stop M w ∈ range (M+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (stop_le M w))
    simp only [sum_ite_eq',g1,g2,if_true] at hh
    simp only [close_q, close_adds, close_ticks, show nonempty (x::a)=1 from rfl,
      show ∀ w, fan (close x w) = width 1 w from fun _ => rfl, Nat.add_comm 1]
    exact hh

end PoweredCatalan
