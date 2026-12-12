import Transversal.Model
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
Transfer of affine relations. Equality of diagonal matrix elements of local
operators determines the whole quadratic form of an affine function, hence its
zero locus on the two supports. This argument allows degenerate codes.
-/

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

namespace Transversal

variable {n : ℕ}

def supp (u : State n) : Finset (Word n) := by
  classical
  exact univ.filter (fun x => u x ≠ 0)

@[simp] theorem mem_supp {u : State n} {x : Word n} : x ∈ supp u ↔ u x ≠ 0 := by
  classical
  simp [supp]

abbrev Coord (n : ℕ) := Option (Fin n)

def feature : Coord n → Word n → ℝ
  | none, _ => 1
  | some i, x => if x i then 1 else 0

def affine (c : Coord n → ℝ) (x : Word n) : ℝ := ∑ i, c i * feature i x

def Full (u : State n) : Prop :=
  ∀ c : Coord n → ℝ, (∀ x ∈ supp u, affine c x = 0) → c = 0

private def diagonal (f : Word n → ℝ) : Operator n :=
  fun x y => if x = y then (f x : ℂ) else 0

private theorem local_diagonal (i j : Fin n) (F : Bool → Bool → ℝ) :
    Local (diagonal (fun x => F (x i) (x j))) := by
  refine ⟨i,j,fun a b c d => if a = c ∧ b = d then ↑(F a b) else 0,?_⟩
  intro x y
  by_cases he : x = y
  · subst y
    simp [diagonal, changed_self]
  · simp only [diagonal, if_neg he]
    split
    next h =>
      have hxy : ¬(x i = y i ∧ x j = y j) := by
        intro heq
        apply he
        funext k
        by_contra hk
        have hmem := h (mem_changed.mpr hk)
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hk heq.1
        · exact hk heq.2
      simp [hxy]
    next => rfl

private theorem local_product (hn : 0 < n) (i j : Coord n) :
    Local (diagonal (fun x => feature i x * feature j x)) := by
  cases i with
  | none =>
    cases j with
    | none => exact local_diagonal ⟨0,hn⟩ ⟨0,hn⟩ (fun _ _ => 1 * 1)
    | some j => exact local_diagonal j j (fun _ b => 1 * (if b then 1 else 0))
  | some i =>
    cases j with
    | none => exact local_diagonal i i (fun b _ => (if b then 1 else 0) * 1)
    | some j => exact local_diagonal i j (fun b d => (if b then 1 else 0) * (if d then 1 else 0))

private theorem pairing_diagonal (u : State n) (f : Word n → ℝ) :
    pairing u (diagonal f) u = ↑(∑ x, Complex.normSq (u x) * f x) := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single x]
  · simp only [diagonal,if_true,Complex.ofReal_mul,← Complex.mul_conj]
    ring
  · intro y _ hne
    simp [diagonal, Ne.symm hne]
  · simp

theorem moment (hn : 0 < n) {u v : State n} (h : Code u v) (i j : Coord n) :
    ∑ x, Complex.normSq (u x) * (feature i x * feature j x) =
    ∑ x, Complex.normSq (v x) * (feature i x * feature j x) := by
  apply Complex.ofReal_injective
  rw [← pairing_diagonal, ← pairing_diagonal]
  exact (h.2.2.2 _ (local_product hn i j)).1

private theorem expand_energy (u : State n) (c : Coord n → ℝ) :
    ∑ x, Complex.normSq (u x) * (affine c x)^2 =
    ∑ i, ∑ j, (c i * c j) * ∑ x, Complex.normSq (u x) * (feature i x * feature j x) := by
  simp only [affine, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  refine sum_congr rfl ?_
  intro x _
  ring

private theorem energy_zero_iff (u : State n) (c : Coord n → ℝ) :
    (∑ x, Complex.normSq (u x) * (affine c x)^2) = 0 ↔
      ∀ x ∈ supp u, affine c x = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))]
  simp only [mem_univ, true_implies, mul_eq_zero, Complex.normSq_eq_zero, sq_eq_zero_iff, mem_supp]
  constructor
  · intro h x hx
    exact (h x).resolve_left hx
  · intro h x
    by_cases hz : u x = 0
    · exact Or.inl hz
    · exact Or.inr (h x hz)

/-- Every affine hyperplane containing either support contains the other. -/
theorem same_affine_relations (hn : 0 < n) {u v : State n} (h : Code u v)
    (c : Coord n → ℝ) :
    (∀ x ∈ supp u, affine c x = 0) ↔ (∀ x ∈ supp v, affine c x = 0) := by
  rw [← energy_zero_iff, ← energy_zero_iff, expand_energy, expand_energy]
  simp_rw [moment hn h]

theorem full_iff (hn : 0 < n) {u v : State n} (h : Code u v) :
    Full u ↔ Full v := by
  unfold Full
  simp_rw [same_affine_relations hn h]

/-- At full affine dimension, every logical eigenstate needs at least n+1 words. -/
theorem Full.card {u : State n} (h : Full u) : n+1 ≤ (supp u).card := by
  let L : (Coord n → ℝ) →ₗ[ℝ] (↥(supp u) → ℝ) :=
    { toFun := fun c x => affine c x.val
      map_add' := by
        intro c d
        ext x
        simp [affine, add_mul, sum_add_distrib]
      map_smul' := by
        intro a c
        ext x
        simp [affine, mul_sum, mul_assoc, mul_add] }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    exact h c (fun x hx => congrFun hc ⟨x,hx⟩)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_pi, Fintype.card_coe, Coord, Fintype.card_option,
    Fintype.card_fin] using hc

end Transversal
