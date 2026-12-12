import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A finite-dimensional error-detection model. A local matrix acts arbitrarily on
the selected sites, with Kronecker deltas on every other site. Repeating the
same site permits weight one. The amplitude conventions are explained in the
written proof.
-/

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

namespace Transversal

abbrev Word (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Word n → ℂ
abbrev Operator (n : ℕ) := Word n → Word n → ℂ

variable {n : ℕ}

def flip (u : Word n) : Word n := fun i => !(u i)

def changed (u v : Word n) : Finset (Fin n) :=
  univ.filter (fun i => u i ≠ v i)

/-- The action is arbitrary on one or two chosen qubits. -/
def Local (E : Operator n) : Prop :=
  ∃ (j k : Fin n) (F : Bool → Bool → Bool → Bool → ℂ),
    ∀ x y, E x y =
      if changed x y ⊆ {j,k} then F (x j) (x k) (y j) (y k) else 0

def pairing (u : State n) (E : Operator n) (v : State n) : ℂ :=
  ∑ x, ∑ y, conj (u x) * E x y * v y

def innerC (u v : State n) : ℂ := ∑ x, conj (u x) * v x

def Code (u v : State n) : Prop :=
  innerC u u = 1 ∧ innerC v v = 1 ∧ innerC u v = 0 ∧
  ∀ E, Local E → pairing u E u = pairing v E v ∧
    pairing u E v = 0 ∧ pairing v E u = 0

/-- On a bit string, the eigenvalue of ⨂ⱼ diag(1,zⱼ) is a product. -/
def prodPhase (z : Fin n → ℂ) (x : Word n) : ℂ :=
  ∏ j, if x j then z j else 1

/-- The projective logical action is diag(1,ζ) for a primitive m-th root ζ. -/
def Realized (n m : ℕ) : Prop :=
  0 < m ∧ ∃ (u v : State n) (z : Fin n → ℂ) (ζ : ℂ),
    Code u v ∧ (∀ j, ‖z j‖ = 1) ∧ IsPrimitiveRoot ζ m ∧
    (∀ x, prodPhase z x * u x = u x) ∧
    (∀ x, prodPhase z x * v x = ζ * v x)

@[simp] theorem mem_changed {x y : Word n} {i : Fin n} :
    i ∈ changed x y ↔ x i ≠ y i := by
  simp [changed]

@[simp] theorem flip_flip (x : Word n) : flip (flip x) = x := by
  ext i
  simp [flip]

theorem changed_self (x : Word n) : changed x x = ∅ := by
  ext i
  simp

theorem changed_flip (x y : Word n) : changed (flip x) (flip y) = changed x y := by
  ext i
  simp [flip]

theorem changed_opposite (x y : Word n) : changed x (flip y) = changed (flip x) y := by
  ext i
  simp only [mem_changed, flip]
  cases x i <;> cases y i <;> decide

theorem changed_swap (x y : Word n) : changed x (flip y) = changed y (flip x) := by
  ext i
  simp only [mem_changed, flip]
  cases x i <;> cases y i <;> decide

theorem Local.zero {E : Operator n} (h : Local E) {x y : Word n}
    (hxy : 3 ≤ (changed x y).card) : E x y = 0 := by
  obtain ⟨j,k,F,hF⟩ := h
  rw [hF, if_neg]
  intro hs
  have hc := Finset.card_le_card hs
  have hi := Finset.card_insert_le j ({k} : Finset (Fin n))
  rw [Finset.card_singleton] at hi
  omega

/-- If the flipped string differs at two or more sites, the two ordered
cross-terms see identical entries of any two-site matrix. -/
theorem Local.swap {E : Operator n} (h : Local E) {x y : Word n}
    (hxy : 2 ≤ (changed x (flip y)).card) : E x (flip y) = E y (flip x) := by
  obtain ⟨j,k,F,hF⟩ := h
  rw [hF,hF,← changed_swap x y]
  split
  next hs =>
    have hcard : ({j,k} : Finset (Fin n)).card ≤ 2 := by
      simpa using Finset.card_insert_le j ({k} : Finset (Fin n))
    have he := Finset.eq_of_subset_of_card_le hs (hcard.trans hxy)
    have agree : ∀ i ∈ ({j,k} : Finset (Fin n)), x i = y i := by
      intro i hi
      rw [← he, mem_changed] at hi
      simp only [flip] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp only [flip, agree j (by simp), agree k (by simp)]
  next => rfl

theorem Local.transpose {E : Operator n} (h : Local E) :
    Local (fun x y => E y x) := by
  obtain ⟨j,k,F,hF⟩ := h
  refine ⟨j,k,fun a b c d => F c d a b,?_⟩
  intro x y
  have hc : changed x y = changed y x := by
    ext i
    simp [ne_comm]
  simp only [hF,hc]

variable {r s : ℕ}

/-- Sparse expansion in the computational basis. -/
def expand (X : Fin r → Word n) (a : Fin r → ℂ) : State n :=
  fun x => ∑ i, if X i = x then a i else 0

theorem sparse_left (X : Fin r → Word n) (a : Fin r → ℂ) (f : Word n → ℂ) :
    (∑ x, conj (expand X a x) * f x) = ∑ i, conj (a i) * f (X i) := by
  unfold expand
  simp only [map_sum, sum_mul]
  rw [Finset.sum_comm]
  simp only [apply_ite (conj : ℂ → ℂ), map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sparse_right (Y : Fin s → Word n) (b : Fin s → ℂ) (f : Word n → ℂ) :
    (∑ y, f y * expand Y b y) = ∑ j, f (Y j) * b j := by
  unfold expand
  simp only [mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem pairing_expand (X : Fin r → Word n) (Y : Fin s → Word n)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (E : Operator n) :
    pairing (expand X a) E (expand Y b) =
      ∑ i, ∑ j, conj (a i) * E (X i) (Y j) * b j := by
  unfold pairing
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sparse_left]
  refine sum_congr rfl ?_
  intro i _
  rw [sparse_right, Finset.mul_sum]

theorem innerC_expand (X : Fin r → Word n) (Y : Fin s → Word n)
    (a : Fin r → ℂ) (b : Fin s → ℂ) :
    innerC (expand X a) (expand Y b) =
      ∑ i, ∑ j, if X i = Y j then conj (a i) * b j else 0 := by
  unfold innerC
  rw [sparse_left]
  simp [expand, mul_sum, mul_ite, eq_comm]

theorem phase_expand (X : Fin r → Word n) (a : Fin r → ℂ)
    (z : Fin n → ℂ) (ζ : ℂ) (h : ∀ i, prodPhase z (X i) = ζ) (x : Word n) :
    prodPhase z x * expand X a x = ζ * expand X a x := by
  unfold expand
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hx : X i = x
  · rw [← hx, h]
  · simp [hx]

end Transversal
