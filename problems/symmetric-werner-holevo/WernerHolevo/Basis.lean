import WernerHolevo.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

open scoped Matrix

variable {n : ℕ} {R : Type} [Fintype R]
variable {w : R → ℂ} {U : R → Operator n}

def hs (X Y : Operator n) := ∑ a, ∑ b, X a b * conj (Y a b)

theorem hs_unitary {X : Operator n} (h : X ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    hs X X = n := by
  have he (a : Fin n) : ∑ b, X a b * conj (X a b) = 1 := by
    have e := congrArg (fun M : Operator n => M a a) (Matrix.mem_unitaryGroup_iff.mp h)
    simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.star_def] using e
  simp [hs,he]

theorem reconstruct (h : ∀ X, mixture w U X = channel X) (X : Operator n) (a b) :
    ∑ i, w i * U i a b * hs X (U i) =
      ((n:ℂ)+1)⁻¹ * (X a b + X b a) := by
  have hm : (∑ c, ∑ d, pair a b c d * X c d) = X a b + X b a := by
    simp only [pair,pick_and,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
      pick_eq,ite_mul,one_mul,zero_mul]
    simp [mul_ite,ite_mul,sum_ite_irrel]
  have hw := (implements_iff w U).mp h
  have he : (∑ c, ∑ d, amplitude w U a b c d * X c d) = ((n:ℂ)+1)⁻¹ * (X a b + X b a) := by
    simp only [hw,mul_assoc,← mul_sum,hm]
  rw [← he]
  simp only [hs,mul_sum,amplitude,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => by ring

/-- At the rank lower bound, a vector orthogonal to the upper-triangular
    coordinate rows must vanish. -/
theorem annihilator (h : ∀ X, mixture w U X = channel X)
    (hc : Fintype.card R = target n) (f : R → ℂ)
    (hf : ∀ a b, ∑ i, w i * U i a b * f i = 0) : ∀ i, f i = 0 := by
  classical
  have hi := Upper.independent h
  have he : Fintype.card (Upper n) = Module.finrank ℂ (R → ℂ) := by
    refine le_antisymm hi.fintype_card_le_finrank ?_
    rw [Module.finrank_pi,hc]
    exact Upper.lower
  have hall (x : R → ℂ) : ∑ i, x i * f i = 0 := by
    have hm : x ∈ Submodule.span ℂ (Set.range (Upper.vec w U)) := by
      rw [hi.span_eq_top_of_card_eq_finrank' he]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      exact hf _ _
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul,sum_add_distrib,hx,hy]
    | smul a x _ hx => simp [mul_assoc,← mul_sum,hx]
  intro i
  simpa [ite_mul] using hall (fun j => if i=j then 1 else 0)

theorem forced_symmetry (h : ∀ X, mixture w U X = channel X)
    (hc : Fintype.card R = target n) (i : R) : (U i)ᵀ = U i := by
  ext c d
  have hg (a b) : ∑ j, w j * U j a b * (conj (U j d c) - conj (U j c d)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    change amplitude w U a b d c - amplitude w U a b c d = 0
    rw [(implements_iff w U).mp h,(implements_iff w U).mp h,pair_swap,sub_self]
  exact (starRingEnd ℂ).injective (sub_eq_zero.mp (annihilator h hc _ hg i))


/-- Weighted orthogonality also holds for arbitrary matrices in a shortest
    expansion. In particular every coefficient must be nonzero. -/
theorem weighted_hs (h : ∀ X, mixture w U X = channel X)
    (hc : Fintype.card R = target n) (i j : R) :
    w i * hs (U i) (U j) = 2 * ((n:ℂ)+1)⁻¹ * pick (i=j) := by
  classical
  have hg (a b) : ∑ k, w k * U k a b *
      (w i * hs (U i) (U k) - 2 * ((n:ℂ)+1)⁻¹ * pick (i=k)) = 0 := by
    have hu : U i b a = U i a b :=
      congrArg (fun M : Operator n => M a b) (forced_symmetry h hc i)
    have he (k : R) : w k * U k a b * (w i * hs (U i) (U k)) =
        w i * (w k * U k a b * hs (U i) (U k)) := by ring
    have hp (k : R) : pick (i=k) = if i=k then 1 else 0 := by
      by_cases e : i=k <;> simp [e]
    simp only [mul_sub,sum_sub_distrib,he,← mul_sum,reconstruct h,hu]
    simp [hp,mul_ite,sum_ite_irrel]
    ring
  exact sub_eq_zero.mp (annihilator h hc _ hg j)

theorem weight_unique (hn : 0 < n) (h : ∀ X, mixture w U X = channel X)
    (hc : Fintype.card R = target n) (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (i : R) : w i = ((target n : ℕ) : ℂ)⁻¹ := by
  have he := weighted_hs h hc i i
  rw [hs_unitary (hu i),pick_yes rfl,mul_one] at he
  have h2 : (2:ℂ) * (target n : ℂ) = n*((n:ℂ)+1) := by
    exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have ht : (target n : ℂ) ≠ 0 := by
    have hp : (0:ℕ) < n * (n+1) := by positivity
    rw [← Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)] at hp
    exact_mod_cast (show target n ≠ 0 by unfold target; omega)
  have hv : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  field_simp at he ⊢
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  linear_combination he + w i * h2

theorem hs_orthogonal (h : ∀ X, mixture w U X = channel X)
    (hc : Fintype.card R = target n) {i j : R} (hij : i ≠ j) : hs (U i) (U j) = 0 := by
  have he := weighted_hs h hc i i
  rw [pick_yes rfl,mul_one] at he
  have hv : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have hw : w i ≠ 0 := by
    intro hi
    rw [hi,zero_mul] at he
    exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (inv_ne_zero hv)) he.symm
  have h' := weighted_hs h hc i j
  rw [pick_no hij,mul_zero] at h'
  exact (mul_eq_zero.mp h').resolve_left hw

end WernerHolevo
