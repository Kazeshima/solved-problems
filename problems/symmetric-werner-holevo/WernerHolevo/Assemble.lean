import WernerHolevo.Combine
import WernerHolevo.Glue

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V I : Type} [Fintype V] [Fintype I]

open scoped Classical

def diagonal (V : Type) [Fintype V] (hn : Fintype.card V ≠ 0) :
    Table V (Fin (Fintype.card V)) where
  entry k a b := if a = b then (root (Fintype.card V) ^ k.val) ^
    (Fintype.equivFin V a).val else 0
  covers a b := a = b
  good k := by
    constructor
    · intro a b
      by_cases h : a = b <;> simp [h, Ne.symm]
    intro a c
    rw [sum_eq_single a]
    · by_cases h : a = c
      · subst c
        simp only [↓reduceIte,pick_yes]
        exact ((unitRoot hn).pow k.val).pow _
      simp [h, Ne.symm h]
    · intro b _ h
      simp [Ne.symm h]
    simp
  coeff := by
    intro a b c d
    by_cases h : a = b
    · subst b
      by_cases k : c = d
      · subst d
        simp only [↓reduceIte]
        rw [harmonic (Fintype.equivFin V a).isLt (Fintype.equivFin V c).isLt]
        by_cases e : a = c
        · subst c
          simp [pair]
          ring
        have hne : (Fintype.equivFin V a).val ≠ (Fintype.equivFin V c).val :=
          fun he => e ((Fintype.equivFin V).injective (Fin.ext he))
        simp [pair,e,hne]
      have h' : ¬ Same a a c d := by
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> contradiction
      simp [k,pair_zero h']
    simp [h]

namespace Table

abbrev Batch (V R I : Type) [Fintype V] [Fintype R] := I → Table V R

variable {R : Type} [Fintype R]

theorem addDiagonal (T : Batch V R I) (hn : Fintype.card V ≠ 0)
    (cover : ∀ a b, a ≠ b → ∃ i, (T i).covers a b)
    (card : 2 * (Fintype.card V + Fintype.card I * Fintype.card R) =
      Fintype.card V * (Fintype.card V + 1)) : Optimal V := by
  let S : Option I → Type := fun i => i.elim (Fin (Fintype.card V)) (fun _ => R)
  letI : ∀ i, Fintype (S i) := fun
    | none => inferInstanceAs (Fintype (Fin (Fintype.card V)))
    | some _ => inferInstanceAs (Fintype R)
  let U : ∀ i, Table V (S i)
    | none => diagonal V hn
    | some i => T i
  apply combine U
  · intro a b
    by_cases h : a = b
    · exact ⟨none,h⟩
    obtain ⟨i,hi⟩ := cover a b h
    exact ⟨some i,hi⟩
  rw [Fintype.card_sigma, Fintype.sum_option]
  change 2 * (Fintype.card (Fin (Fintype.card V)) + ∑ _ : I, Fintype.card R) = _
  simpa using card

theorem single (U : Table V R) (h : ∀ a b, U.covers a b)
    (card : 2 * Fintype.card R = Fintype.card V * (Fintype.card V + 1)) :
    Optimal V := ⟨R, inferInstance, U,h,card⟩

end Table

theorem Optimal.congr {W : Type} [Fintype W] (h : Optimal V) (e : W ≃ V) : Optimal W := by
  obtain ⟨R,_,T,hT,hc⟩ := h
  let U : Table W R := {
    entry := fun r a b => T.entry r (e a) (e b)
    covers := fun a b => T.covers (e a) (e b)
    good := fun r => {
      symm := fun _ _ => (T.good r).symm _ _
      gram := by
        intro a c
        rw [e.sum_comp (fun b => T.entry r (e a) b * conj (T.entry r (e c) b)),
          (T.good r).gram]
        simp
    }
    coeff := by
      intro a b c d
      rw [T.coeff, Fintype.card_congr e]
      simp [pair]
  }
  exact ⟨R, inferInstance, U, fun _ _ => hT _ _, by rwa [Fintype.card_congr e]⟩

theorem assemble (P : I → Packet V) (hn : Fintype.card V ≠ 0)
    (cover : ∀ a b, ∃ i, (P i).covers a b)
    (card : 4 * Fintype.card I = Fintype.card V + 1) : Optimal V := by
  apply Table.combine (R := fun _ => Bool × Fin (Fintype.card V))
    (fun i => (P i).table hn) cover
  simp
  rw [← card]
  ring

theorem assembleDiag (P : I → Packet V) (hn : Fintype.card V ≠ 0)
    (cover : ∀ a b, a ≠ b → ∃ i, (P i).covers a b)
    (card : 4 * Fintype.card I + 1 = Fintype.card V) : Optimal V := by
  apply Table.addDiagonal (fun i => (P i).table hn) hn cover
  simp
  rw [← card]
  ring

end WernerHolevo
