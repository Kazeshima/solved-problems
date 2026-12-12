import SparseWH.Light

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Light

variable {V W : Type} [Fintype V] [Fintype W]

def block (P : Light V) (Q : Light W) : Mat (V ⊕ W)
  | .inl a, .inl b => P.M a b
  | .inr a, .inr b => Q.M a b
  | _, _ => 0

def offset (P : Light V) (Q : Light W) : V ⊕ W → V ⊕ W → ℕ
  | .inl a, .inl b => P.freq a b
  | .inr a, .inr b => Q.freq a b + Fintype.card V
  | _, _ => 0

def join (P : Light V) (Q : Light W) : Light (V ⊕ W) where
  M := P.block Q
  freq := P.offset Q
  symm := by
    rintro (a|a) (b|b)
    · exact P.symm a b
    · rfl
    · rfl
    exact Q.symm a b
  swap := by
    rintro (a|a) (b|b)
    · exact P.swap a b
    · rfl
    · rfl
    simp [offset,Q.swap a b]
  gram := by
    rintro z hz (a|a) (c|c)
    · simpa [Fintype.sum_sum_type,block,offset] using P.gram z hz a c
    · simp [Fintype.sum_sum_type,block,offset]
    · simp [Fintype.sum_sum_type,block,offset]
    simp only [Fintype.sum_sum_type,block,offset,zero_mul,sum_const_zero,zero_add,Sum.inr.injEq]
    rw [← Q.gram z hz]
    refine sum_congr rfl fun b _ => ?_
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc (Q.M c b),(hz.pow _).scale]
  bound := by
    rintro (a|a) (b|b) ha
    · rw [Fintype.card_sum]
      exact lt_of_lt_of_le (P.bound _ _ ha) (Nat.le_add_right _ _)
    · exact (ha rfl).elim
    · exact (ha rfl).elim
    simp only [offset,Fintype.card_sum]
    have := Q.bound _ _ ha
    omega
  weight := by
    rintro (a|a) (b|b) h
    · simp only [block, Sum.inl.injEq]
      exact P.weight _ _ h
    · exact (h rfl).elim
    · exact (h rfl).elim
    simp only [block, Sum.inr.injEq]
    exact Q.weight _ _ h
  inject := by
    rintro (a|a) (b|b) (c|c) (d|d) ha hc he <;>
      simp only [block,offset,ne_eq,not_true_eq_false] at *
    · simpa [Same] using P.inject _ _ _ _ ha hc he
    · have := P.bound _ _ ha
      omega
    · have := P.bound _ _ hc
      omega
    simpa [Same] using Q.inject _ _ _ _ ha hc (Nat.add_right_cancel he)
  sparse := by
    rintro (a|a)
    · simpa [block,width,Fintype.sum_sum_type] using P.sparse a
    simpa [block,width,Fintype.sum_sum_type] using Q.sparse a

def empty [IsEmpty V] : Light V where
  M := fun _ _ => 0
  freq := fun _ _ => 0
  symm a := isEmptyElim a
  swap a := isEmptyElim a
  gram _ _ a := isEmptyElim a
  bound a := isEmptyElim a
  weight a := isEmptyElim a
  inject a := isEmptyElim a
  sparse a := isEmptyElim a

end Light

end SparseWH
