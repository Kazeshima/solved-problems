import SparseWH.Six

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

/-- Version of WernerHolevo.Table allowing integral multiplicities
    before the final row count. -/
structure Batch (V R : Type) [Fintype V] [Fintype R] where
  entry : R → Mat V
  good : ∀ i, Good (entry i)
  thin : ∀ i, Sparse 2 (entry i)
  mult : V → V → ℕ
  coeff : ∀ a b c d,
    2 * ∑ i, entry i a b * conj (entry i c d) = Fintype.card V * (mult a b : ℂ) * pair a b c d

namespace Batch

def exactOne (T : Table V R) (h : ∀ i, Sparse 2 (T.entry i)) : Batch V R where
  entry := T.entry
  good := T.good
  thin := h
  mult a b := if T.covers a b then 1 else 0
  coeff a b c d := by
    rw [T.coeff]
    by_cases h : T.covers a b <;> simp [h]

variable {A : I → Type} [∀ i, Fintype (A i)]

def many (T : ∀ i, Batch V (A i)) : Batch V (Σ i, A i) where
  entry i := (T i.1).entry i.2
  good i := (T i.1).good i.2
  thin i := (T i.1).thin i.2
  mult a b := ∑ i,(T i).mult a b
  coeff a b c d := by
    rw [Fintype.sum_sigma,mul_sum,Nat.cast_sum,mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => (T i).coeff _ _ _ _

theorem include_one (T : ∀ i, Batch V (A i)) (i : I) (a b) :
    (T i).mult a b ≤ (many T).mult a b :=
  single_le_sum (f := fun j => (T j).mult a b) (fun _ _ => Nat.zero_le _) (mem_univ i)

open Table

theorem row_mass (D : Batch V R) (a : V) :
    2 * Fintype.card R = Fintype.card V * ∑ b, D.mult a b * size a b := by
  apply (Nat.cast_inj (R := ℂ)).mp
  push_cast
  rw [mul_sum]
  have hb (b : V) :
      Fintype.card V * ((D.mult a b : ℂ) * size a b) =
      2 * (∑ i, D.entry i a b * conj (D.entry i a b)) := by
    rw [size_cast,D.coeff,mul_assoc]
  simp_rw [hb]
  rw [← mul_sum, sum_comm]
  have hr (i : R) : ∑ b, D.entry i a b * conj (D.entry i a b) = 1 := by
    rw [← pick_yes (p := a=a) rfl]
    exact (D.good i).gram a a
  simp [hr]

theorem complete (D : Batch V R) (h : ∀ a b, 1 ≤ D.mult a b)
    (card : 2 * Fintype.card R = Fintype.card V * (Fintype.card V + 1)) :
    Witness V 2 := by
  refine ⟨R,inferInstance,⟨D.entry,fun _ _ => True,D.good,?_⟩,D.thin,fun _ _ => trivial,card⟩
  intro a b c d
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hr := Nat.eq_of_mul_eq_mul_left hn (card.symm.trans (D.row_mass a))
  have hs : ∑ b, size a b = Fintype.card V + 1 := by
    simp [size, sum_add_distrib]
  have hi (x : V) (_ : x ∈ univ) : size a x ≤ D.mult a x * size a x :=
    Nat.le_mul_of_pos_left _ (h a x)
  have he := (sum_eq_sum_iff_of_le hi).mp (hs.trans hr) b (mem_univ _)
  have hb : 0 < size a b := by unfold size; omega
  have hu := Nat.eq_of_mul_eq_mul_right hb (he.symm.trans (one_mul _).symm)
  rw [D.coeff,hu]
  simp

end Batch

end Triad

end SparseWH
