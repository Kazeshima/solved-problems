import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Signed enumeration of independent sets of a cycle via a transfer matrix. -/

namespace SmallCoupling
namespace Cycle

def edge (a b : Bool) : ℤ := if a then if b then 0 else -1 else 1

def prepend {n : ℕ} (a : Bool) (x : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons (α := fun _ => Bool) a x

def append {n : ℕ} (x : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool :=
  Fin.snoc (α := fun _ => Bool) x b

def path {n : ℕ} (a b : Bool) (x : Fin n → Bool) :=
  ∏ i : Fin (n+1), edge (prepend a x i) (append x b i)

theorem shift {n : ℕ} (x : Fin n → Bool) (a b : Bool) (i : Fin (n+1)) :
    append (prepend a x) b i.succ = append x b i := by
  induction i using Fin.lastCases with
  | last =>
    rw [show (Fin.last n).succ = Fin.last (n+1) from rfl, append, append, Fin.snoc_last,
      Fin.snoc_last]
  | cast i =>
    rw [show i.castSucc.succ = i.succ.castSucc from rfl,
      append, append, Fin.snoc_castSucc, Fin.snoc_castSucc, prepend, Fin.cons_succ]

theorem path_cons {n : ℕ} (x : Fin n → Bool) (a b c : Bool) :
    path a b (prepend c x) = edge a c * path c b x := by
  have e : append (prepend c x) b 0 = c := by
    change append (prepend c x) b (0 : Fin (n+1)).castSucc = _
    rw [append, Fin.snoc_castSucc, prepend, Fin.cons_zero]
  rw [path, Fin.prod_univ_succ, e, path]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [shift, prepend, Fin.cons_succ]

def transfer (n : ℕ) (a b : Bool) := ∑ x : Fin n → Bool, path a b x

theorem transfer_zero (a b : Bool) : transfer 0 a b = edge a b := by
  rw [transfer, Fintype.sum_unique, path, Fin.prod_univ_succ]
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, prepend, Fin.cons_zero, append]
  exact congrArg (edge a) (Fin.snoc_last (α := fun _ : Fin 1 => Bool) b _)

theorem transfer_step (n : ℕ) (a b : Bool) :
    transfer (n+1) a b = edge a true * transfer n true b + edge a false * transfer n false b := by
  rw [transfer, ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  change ∑ x : Fin n → Bool, path a b (prepend true x) +
    ∑ x : Fin n → Bool, path a b (prepend false x) = _
  simp only [path_cons, ← Finset.mul_sum, transfer]

theorem three (n : ℕ) (a b : Bool) : transfer (n+3) a b = -transfer n a b := by
  simp only [transfer_step (n+2), transfer_step (n+1), transfer_step n]
  cases a <;> simp [edge]

def trace (n : ℕ) := transfer n true true + transfer n false false

theorem trace_ne (n : ℕ) : trace n ≠ 0 := by
  match n with
  | 0 => norm_num [trace, transfer_zero, edge]
  | 1 => norm_num [trace, transfer_step, transfer_zero, edge]
  | 2 => norm_num [trace, transfer_step, transfer_zero, edge]
  | n+3 =>
    have h : trace (n+3) = -trace n := by rw [trace, three, three, trace]; ring
    rw [h]
    exact neg_ne_zero.mpr (trace_ne n)

theorem cycle_shift {n : ℕ} (x : Fin n → Bool) (a : Bool) (i : Fin (n+1)) :
    prepend a x (i+1) = append x a i := by
  induction i using Fin.lastCases with
  | last => rw [Fin.last_add_one, prepend, Fin.cons_zero, append, Fin.snoc_last]
  | cast i =>
    have h : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one, if_neg (by simp)]
      rfl
    rw [h, prepend, Fin.cons_succ, append, Fin.snoc_castSucc]

theorem cycle_sum (n : ℕ) :
    (∑ x : Fin (n+1) → Bool, ∏ i, edge (x i) (x (i+1))) = trace n := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have h (a : Bool) :
      (∑ x : Fin n → Bool, ∏ i, edge (prepend a x i) (prepend a x (i+1))) = transfer n a a := by
    simp only [cycle_shift, transfer, path]
  exact congrArg₂ HAdd.hAdd (h true) (h false)

end Cycle
end SmallCoupling
