import WernerHolevo.Core
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

open scoped Matrix

abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {R : Type} [Fintype R]

/-- Transpose in the computational basis. -/
def channel (X : Operator n) : Operator n :=
  ((n:ℂ)+1)⁻¹ • (X.trace • (1 : Operator n) + Xᵀ)

def mixture (w : R → ℂ) (U : R → Operator n) (X : Operator n) :=
  ∑ r, w r • (U r * X * (U r)ᴴ)

def amplitude (w : R → ℂ) (U : R → Operator n) (a b c d : Fin n) :=
  ∑ r, w r * U r a b * conj (U r c d)

theorem mixture_entry (w : R → ℂ) (U : R → Operator n) (X : Operator n) (a c) :
    mixture w U X a c = ∑ b, ∑ d, amplitude w U a b c d * X b d := by
  simp only [mixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,amplitude,sum_mul,mul_sum]
  rw [sum_comm]
  conv =>
    lhs
    arg 2
    ext d
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
  ring

theorem pick_and {p q : Prop} : pick (p ∧ q) = pick p * pick q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem pick_eq (a b : Fin n) : pick (a=b) = if a=b then 1 else 0 := by
  by_cases h : a=b <;> simp [h]

theorem kernel_apply (X : Operator n) (a c : Fin n) :
    (∑ b, ∑ d, pair a b c d * X b d) = (X.trace • (1 : Operator n) + Xᵀ) a c := by
  simp only [pair,pick_and,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
    pick_eq,ite_mul,one_mul,zero_mul,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Matrix.transpose_apply]
  simp [Matrix.trace,mul_ite,ite_mul, sum_ite_irrel]

theorem channel_entry (X : Operator n) (a c) :
    channel X a c = ∑ b, ∑ d, ((n:ℂ)+1)⁻¹ * pair a b c d * X b d := by
  simp only [channel,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,kernel_apply]

theorem implements_iff (w : R → ℂ) (U : R → Operator n) :
    (∀ X, mixture w U X = channel X) ↔
      ∀ a b c d, amplitude w U a b c d = ((n:ℂ)+1)⁻¹ * pair a b c d := by
  constructor
  · intro h a b c d
    let B : Operator n := Matrix.of fun i j => if i=b then if j=d then 1 else 0 else 0
    have e := congrArg (fun M : Operator n => M a c) (h B)
    dsimp only at e
    rw [mixture_entry,channel_entry] at e
    simpa [B,mul_ite,sum_ite_irrel] using e
  intro h X
  ext a c
  simp only [mixture_entry,channel_entry,h]

theorem Good.unitary {X : Mat (Fin n)} (h : Good X) :
    Matrix.of X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.of_apply,Complex.star_def,h.gram,pick_eq,Matrix.one_apply]

def target (n : ℕ) := n*(n+1)/2

def Uniform (n : ℕ) : Prop :=
  ∃ U : Fin (target n) → Operator n,
    (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ (U i)ᵀ = U i) ∧
    ∀ X, mixture (fun _ => ((target n:ℕ) : ℂ)⁻¹) U X = channel X

theorem Optimal.uniform (hn : 0 < n) (h : Optimal (Fin n)) : Uniform n := by
  obtain ⟨R,_,T,hT,hc⟩ := h
  rw [Fintype.card_fin] at hc
  have he : Fintype.card (Fin (target n)) = Fintype.card R := by
    rw [Fintype.card_fin,target,← hc]
    omega
  let e := Fintype.equivOfCardEq he
  let U (i) := Matrix.of (T.entry (e i))
  refine ⟨U,?_,(implements_iff _ _).mpr ?_⟩
  · intro i
    refine ⟨(T.good (e i)).unitary,?_⟩
    ext a b
    exact (T.good (e i)).symm b a
  intro a b c d
  have hg := T.coeff a b c d
  rw [pick_yes (hT a b),mul_one,Fintype.card_fin] at hg
  rw [Fintype.card_fin] at he
  have hv : 2 * ((target n : ℕ) : ℂ) = n*((n:ℂ)+1) := by
    rw [he]
    exact_mod_cast hc
  have ht : 0 < target n := by
    rw [he]
    have hn' : 0 < n*(n+1) := by positivity
    omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn'' : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have ht' : (target n : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [amplitude,U,Matrix.of_apply,mul_assoc,← mul_sum]
  rw [e.sum_comp (fun i => T.entry i a b * conj (T.entry i c d))]
  field_simp
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  linear_combination ((n:ℂ)+1) * hg - pair a b c d * hv

end WernerHolevo
