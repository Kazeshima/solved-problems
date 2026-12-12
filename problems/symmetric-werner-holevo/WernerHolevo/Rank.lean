import WernerHolevo.Channel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {n : ℕ} {R : Type} [Fintype R]

abbrev Upper (n : ℕ) := {e : Fin n × Fin n // e.1 ≤ e.2}

namespace Upper

def sort : (Fin n × Fin n) ⊕ Fin n → Upper n ⊕ Upper n
  | .inl (i,j) => if h : i ≤ j then .inl ⟨(i,j),h⟩ else .inr ⟨(j,i),le_of_not_ge h⟩
  | .inr i => .inr ⟨(i,i),le_rfl⟩

def recover : Upper n ⊕ Upper n → (Fin n × Fin n) ⊕ Fin n
  | .inl p => .inl p.val
  | .inr p => if p.val.1=p.val.2 then .inr p.val.1 else .inl (p.val.2,p.val.1)

theorem lower : target n ≤ Fintype.card (Upper n) := by
  have inv : Function.LeftInverse (recover (n := n)) sort := by
    rintro (⟨i,j⟩|i)
    · rw [sort]
      split
      · rfl
      rename_i h
      simp [recover,show j ≠ i by omega]
    simp [sort,recover]
  have h := Fintype.card_le_of_injective sort inv.injective
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  rw [target,mul_add,mul_one]
  omega

theorem distinct {a b : Upper n} (h : a ≠ b) :
    pair a.1.1 a.1.2 b.1.1 b.1.2 = 0 := by
  apply pair_zero
  have ha := a.2
  have hb := b.2
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · exact h (Subtype.ext (Prod.ext h₁ h₂))
  exact h (Subtype.ext (Prod.ext (by omega) (by omega)))

theorem diagonal (a : Upper n) : pair a.1.1 a.1.2 a.1.1 a.1.2 ≠ 0 := by
  rw [pair_self]
  by_cases h : a.1.1=a.1.2 <;> norm_num [h]

def vec (w : R → ℂ) (U : R → Operator n) (a : Upper n) (r : R) :=
  w r * U r a.1.1 a.1.2

theorem independent {w : R → ℂ} {U : R → Operator n}
    (h : ∀ X, mixture w U X = channel X) : LinearIndependent ℂ (vec w U) := by
  have hw := (implements_iff w U).mp h
  rw [Fintype.linearIndependent_iff]
  intro f hf b
  have dot : ∑ a, f a * amplitude w U a.1.1 a.1.2 b.1.1 b.1.2 = 0 := by
    simp only [amplitude,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    simp_rw [← mul_assoc, ← sum_mul]
    have hr := congrFun hf r
    simp only [sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,vec] at hr
    simp only [mul_assoc] at hr ⊢
    rw [hr,zero_mul]
  simp_rw [hw] at dot
  rw [sum_eq_single b] at dot
  · have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    exact (mul_eq_zero.mp dot).resolve_right (mul_ne_zero (inv_ne_zero hn) (diagonal b))
  · intro a _ ha
    rw [distinct ha,mul_zero,mul_zero]
  simp

end Upper

/-- Even arbitrary complex weights and arbitrary Kraus matrices require this many terms. -/
theorem rank_lower {w : R → ℂ} {U : R → Operator n}
    (h : ∀ X, mixture w U X = channel X) : target n ≤ Fintype.card R := by
  have hi := (Upper.independent h).fintype_card_le_finrank
  rw [Module.finrank_pi] at hi
  exact le_trans Upper.lower hi

end WernerHolevo
