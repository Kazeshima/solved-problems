import NextMoment.Join
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A finite lattice gas. The oriented pair factors may be asymmetric. -/

namespace NextMoment
structure Gas (S : Type*) where
  pair : S → S → ℝ
  diag : ∀ p, pair p p = 1

noncomputable section
namespace Gas
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {S A V : Type*} [DecidableEq S] [DecidableEq A] [DecidableEq V]
  (M : Gas S) (b : S → ℝ)

def link (p q : S) := if p = q then 0 else M.pair p q * M.pair q p

theorem link_symm (p q : S) : M.link p q = M.link q p := by
  by_cases e : p = q
  · rw [e]
  · simp [link,e,Ne.symm e,mul_comm]

@[simp] theorem link_self (p : S) : M.link p p = 0 := if_pos rfl

def pin (p : S) (q : S) := b q * M.link p q

theorem pin_pin (p q : S) : M.pin (M.pin b p) q = M.pin (M.pin b q) p := by
  funext t
  unfold pin
  ring

def weight (T : Finset S) := (∏ x ∈ T, b x) * ∏ x ∈ T, ∏ y ∈ T, M.pair x y

theorem weight_insert {p : S} {T : Finset S} (hp : p ∉ T) :
    M.weight b (insert p T) = b p * M.weight (M.pin b p) T := by
  have he (q : S) (hq : q ∈ T) : M.pin b p q = b q * (M.pair p q * M.pair q p) := by
    simp [pin,link,ne_of_mem_of_not_mem hq hp |>.symm]
  rw [weight,weight,prod_insert hp,prod_insert hp]
  simp_rw [prod_insert hp]
  rw [M.diag,prod_congr rfl he]
  simp only [prod_mul_distrib]
  ring

/-- Coincident occurrences of a physical site have zero weight. -/
def pull (y : A → S) : Gas A where
  pair i j := if i ≠ j ∧ y i = y j then 0 else M.pair (y i) (y j)
  diag i := by simp [M.diag]

@[simp] theorem link_pull (y : A → S) (i j : A) :
    (M.pull y).link i j = M.link (y i) (y j) := by
  by_cases e : i = j
  · simp [e]
  by_cases h : y i = y j
  · simp [link,pull,e,h]
  · simp [link,pull,e,h,Ne.symm h]

def activity (y : A → S) (T : Finset A) := (M.pull y).weight (b ∘ y) T

theorem activity_insert (y : A → S) {p : A} {T : Finset A} (hp : p ∉ T) :
    M.activity b y (insert p T) = b (y p) * M.activity (M.pin b (y p)) y T := by
  rw [activity,weight_insert _ _ hp,activity]
  have h : (M.pull y).pin (b ∘ y) p = (M.pin b (y p)) ∘ y := by
    funext j
    simp [pin]
  rw [h]
  rfl

theorem activity_congr {T : Finset A} {y z : A → S} (h : ∀ i ∈ T, y i = z i) :
    M.activity b y T = M.activity b z T := by
  unfold activity weight
  congr 1
  · exact prod_congr rfl (fun i hi => by simp [h i hi])
  · apply prod_congr rfl
    intro i hi
    apply prod_congr rfl
    intro j hj
    simp [pull,h i hi,h j hj]

end Gas
end
end NextMoment
