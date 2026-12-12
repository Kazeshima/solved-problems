import SparseWH.Ternary

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

abbrev Site (V : Type) := X ⊕ X × V

def tag : Site V → Option X := Sum.elim some (fun _ => none)

def corner (t : Bool) (h : X) : Mat (Option X)
  | some a, some b => Qutrit.M h t a b
  | _, _ => 0

def core (t : Bool) (a b c d : Option X) :=
  2 * ∑ h, corner t h a b * conj (corner t h c d)

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

namespace Tone

variable (P : Light V)

def M (t : Bool) (h : X) (k : K V) : Mat (Site V)
  | .inl a, .inl b => Qutrit.M h t a b
  | .inr a, .inr b => field P h k a b
  | _, _ => 0

def hit : Site V → Site V → Prop
  | .inr a, .inr b => covers P a b
  | _, _ => False

theorem good (t h k) : Good (M P t h k) := by
  constructor
  · rintro (a|a) (b|b)
    · exact (Qutrit.good h t).symm a b
    · rfl
    · rfl
    exact (field_good P h k).symm a b
  rintro (a|a) (b|b)
  · simpa [Fintype.sum_sum_type,M] using (Qutrit.good h t).gram a b
  · simp [Fintype.sum_sum_type,M]
  · simp [Fintype.sum_sum_type,M]
  simpa [Fintype.sum_sum_type,M] using (field_good P h k).gram a b

theorem thin (t h k) : Sparse 2 (M P t h k) := by
  rintro (a|a)
  · simpa [width,Fintype.sum_sum_type,M] using Qutrit.sparse h t a
  simpa [width,Fintype.sum_sum_type,M] using field_sparse P h k a

theorem coeff (t : Bool) (a b c d : Site V) :
    2 * (∑ h, ∑ k, M P t h k a b * conj (M P t h k c d)) =
      length V * core t (tag a) (tag b) (tag c) (tag d) +
        3 * length V * pick (hit P a b) * pair a b c d := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d <;>
    simp only [M,tag,Sum.elim_inl,Sum.elim_inr,core,corner,hit,map_zero,zero_mul,mul_zero,
      sum_const_zero,pick_no (p := False) (by simp),zero_add,add_zero] <;> try simp [pair]
  · simp [K,← mul_sum]
    ring
  · simp [←mul_sum, ← map_sum, field_vanish]
  · simp [←sum_mul,field_vanish]
  simpa [pair] using field_coeff P a b c d

end Tone

end Triad

end SparseWH
