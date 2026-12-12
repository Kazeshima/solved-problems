import SemiBaxter.Equation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Each label has an ordered list of children. Equal labels at different
sites have their full multiplicities in these sums.
-/

noncomputable section
namespace SemiBaxter

open Finset

abbrev Pair := ℕ × ℕ
abbrev Stack := List ℕ

def sizeA (s : Pair) : ℕ := s.1 + s.2

def nextA (s : Pair) : List Pair :=
  let (h,k) := s
  ((List.range h).map fun i => (i + 1, k + (h - i))) ++
    ((List.range (k + 1)).reverse.map fun i => (h + 1, i))

/-- The entry k on the stack denotes a block of k+1 active letters. -/
def mass : Stack → ℕ
  | [] => 0
  | k :: s => k + 1 + mass s

/-- The new top will hold d+1 letters if no more blocks are taken. -/
def picks (d : ℕ) : Stack → List Stack
  | [] => [[d]]
  | k :: s =>
      ((List.range (k + 1)).reverse.map fun j => d :: j :: s) ++ picks (d + (k + 1)) s

def nextB : Stack → List Stack := picks 0

def walk {α : Type} (next : α → List α) (size : α → ℕ) : ℕ → α → Poly
  | 0, s => mon (size s)
  | n + 1, s => ((next s).map (walk next size n)).sum

def output (n : ℕ) : Op →+ Poly where
  toFun A := atDeg n A (mon 0)
  map_zero' := by simp
  map_add' := by intros; simp

@[simp] theorem output_start (k : ℕ) :
    output 0 (X ^ k * e) = mon k := by
  change atDeg 0 (X ^ k * e) (mon 0) = _
  simpa only [one_mul, atDeg, PowerSeries.coeff_one, if_pos rfl, Module.End.one_apply]
    using at_col 1 0 k 0

@[simp] theorem output_later (k n : ℕ) :
    output (n+1) (X ^ k * e) = 0 := by
  change atDeg (n+1) (X ^ k * e) (mon 0) = _
  simpa only [one_mul, atDeg, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false,
    LinearMap.zero_apply] using at_col 1 (n+1) k 0

@[simp] theorem output_zero_t (A : Op) : output 0 (t * A) = 0 := by
  change atDeg 0 (t * A) (mon 0) = 0
  rw [at_zero_t]; rfl

@[simp] theorem output_succ_t (n : ℕ) (A : Op) : output (n+1) (t * A) = output n A := by
  change atDeg (n+1) (t * A) (mon 0) = _
  rw [at_succ_t]; rfl

theorem solution {α : Type} (next : α → List α) (size : α → ℕ) (A : α → Op)
    (h : ∀ s, A s = X ^ size s * e + t * ((next s).map A).sum) (n : ℕ) (s : α) :
    walk next size n s = output n (A s) := by
  induction n generalizing s with
  | zero => rw [walk, h s, map_add, output_zero_t, add_zero, output_start]
  | succ n ih =>
    rw [walk, h s, map_add, output_succ_t, output_later, zero_add, map_list_sum, List.map_map]
    rw [show walk next size n = (⇑(output n)) ∘ A from funext ih]

theorem range_op (k : ℕ) (f : ℕ → Op) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.sum_range_succ, ih, sum_range_succ]

end SemiBaxter
