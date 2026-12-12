import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {d n : ℕ} {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

theorem combine {R : I → Type} [∀ i, Fintype (R i)] (T : ∀ i, Table V (R i))
    (hs : ∀ i r, Sparse d ((T i).entry r))
    (h : ∀ a b, ∃ i, (T i).covers a b)
    (card : 2 * Fintype.card (Σ i, R i) = Fintype.card V * (Fintype.card V + 1)) :
    Witness V d := by
  refine ⟨Σ i, R i, inferInstance, ⟨Table.rows T, fun _ _ => True,
    fun r => (T r.1).good r.2, ?_⟩, fun r => hs r.1 r.2, fun _ _ => trivial, card⟩
  intro a b c e
  rw [Table.mult_coeff, Table.mult_one T h card]
  simp

/-- Add one family to an indexed batch. -/
theorem finish {R S : Type} [Fintype R] [Fintype S]
    (Z : Table V S) (T : I → Table V R)
    (hz : ∀ i, Sparse d (Z.entry i)) (hs : ∀ i r, Sparse d ((T i).entry r))
    (cover : ∀ a b, Z.covers a b ∨ ∃ i, (T i).covers a b)
    (card : 2 * (Fintype.card S + Fintype.card I * Fintype.card R) =
      Fintype.card V * (Fintype.card V + 1)) : Witness V d := by
  let A : Option I → Type := fun i => i.elim S (fun _ => R)
  letI : ∀ i, Fintype (A i) := fun
    | none => inferInstanceAs (Fintype S)
    | some _ => inferInstanceAs (Fintype R)
  let U : ∀ i, Table V (A i)
    | none => Z
    | some i => T i
  apply combine U
  · rintro (_|i)
    · exact hz
    exact hs i
  · intro a b
    rcases cover a b with h | ⟨i,h⟩
    · exact ⟨none,h⟩
    exact ⟨some i,h⟩
  rw [Fintype.card_sigma, Fintype.sum_option]
  change 2 * (Fintype.card S + ∑ _ : I, Fintype.card R) = _
  simpa using card

theorem thin_diagonal (hn : Fintype.card V ≠ 0) (i) :
    Sparse 1 ((diagonal V hn).entry i) := by
  intro a
  exact sparse_single a (fun b hb => if_neg (Ne.symm hb))

/-- The union of the two layers is always at most four-sparse. -/
theorem packet_four (P : Packet V) (hne : Fintype.card V ≠ 0) (i) :
    Sparse 4 ((P.table hne).entry i) := by
  intro a
  let T (_ : Unit) := P.table hne
  have he := Table.row_mass T a
  have ht : 4 = ∑ b, Table.mult T a b * Table.size a b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
    rw [← he]
    simp
    ring
  rw [ht, width]
  refine sum_le_sum fun b _ => ?_
  split_ifs with h
  · have hb : P.covers a b := by
      by_contra hb
      exact h (by
        change (P.chart a b).atPhase i.1 _ = 0
        rw [Slot.atPhase,Slot.dead hb,zero_mul])
    have hm : Table.mult T a b = 1 := by
      simp only [Table.mult,Fintype.sum_unique]
      exact if_pos hb
    rw [hm,one_mul,Table.size]
    omega
  exact Nat.zero_le _

end SparseWH
