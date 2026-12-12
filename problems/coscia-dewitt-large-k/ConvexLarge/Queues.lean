import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Permutation

/-! Edges are stored as ordered queues at their sources. A run reads
one entry on each visit and records the sources in order. -/
namespace ConvexLarge
open List

abbrev Queues (V : Type) := V → List V

variable {V : Type} [DecidableEq V]

inductive Run : Queues V → V → List V → Queues V → V → Prop
  | stop {Q : Queues V} {x} : Run Q x [] Q x
  | step {Q R : Queues V} {x y z p t} (head : Q x = y::t)
      (rest : Run (Function.update Q x t) y p R z) : Run Q x (x::p) R z

def Tour (Q : Queues V) (x : V) (p : List V) := Run Q x p (fun _ => []) x

variable {Q R : Queues V} {x y z : V} {t p : List V}

theorem Run.counts (h : Run Q x p R z) (v : V) :
    (Q v).length = p.count v + (R v).length := by
  induction h with
  | stop => simp
  | @step Q R x y z p t head _ ih =>
    by_cases he : v=x
    · subst v
      simp only [Function.update_self] at ih
      rw [head,length_cons,count_cons_self]
      omega
    rw [Function.update_of_ne he] at ih
    rw [count_cons_of_ne (Ne.symm he)]
    exact ih

theorem Run.rest (h : Run Q x p R z) (v : V) : R v <:+ Q v := by
  induction h with
  | stop => exact suffix_rfl
  | @step Q R x y z p t head _ ih =>
    apply ih.trans
    by_cases he : v=x
    · subst v
      rw [Function.update_self,head]
      exact suffix_cons _ _
    rw [Function.update_of_ne he]

theorem Run.first (h : Run Q x p R z) : p.headD z = x := by
  cases h <;> rfl

theorem Tour.counts (h : Tour Q x p) (v : V) : p.count v = (Q v).length :=
  by simpa using (Run.counts h v).symm

variable [Fintype V]

def size (Q : Queues V) := ∑ x, (Q x).length

def incoming (Q : Queues V) (v : V) := ∑ x, (Q x).count v

def Balanced (Q : Queues V) := ∀ v, incoming Q v = (Q v).length

theorem sum_update (head : Q x = y::t) (f : List V → ℕ) {d : ℕ}
    (h : f (y::t) = f t + d) :
    (∑ u, f (Q u)) = (∑ u, f (Function.update Q x t u)) + d := by
  have he (u : V) : f (Q u) = f (Function.update Q x t u) + (if u=x then d else 0) := by
    by_cases hh : u=x
    · subst u; simpa [head] using h
    simp [hh]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

theorem size_update (head : Q x = y::t) : size Q = size (Function.update Q x t) + 1 :=
  sum_update head List.length rfl

theorem incoming_update (head : Q x = y::t) (v : V) :
    incoming Q v = incoming (Function.update Q x t) v + (if y=v then 1 else 0) := by
  apply sum_update head (fun l => l.count v)
  by_cases h : y=v <;> simp [h]

theorem run_max (Q : Queues V) (x : V) :
    ∃ p R z, Run Q x p R z ∧ R z = [] := by
  obtain ⟨n,hn⟩ : ∃ n, size Q ≤ n := ⟨_,le_refl _⟩
  induction n generalizing Q x with
  | zero =>
    cases h : Q x with
    | nil => exact ⟨[],Q,x,.stop,h⟩
    | cons y t => have := size_update h; omega
  | succ n ih =>
    cases h : Q x with
    | nil => exact ⟨[],Q,x,.stop,h⟩
    | cons y t =>
      obtain ⟨p,R,z,hr,he⟩ := ih (Function.update Q x t) y (by have := size_update h; omega)
      exact ⟨x::p,R,z,.step h hr,he⟩

end ConvexLarge
