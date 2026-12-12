import WernerHolevo.Assemble

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V W R : Type} [Fintype V] [Fintype W] [Fintype R]

def Table.pull (P : Table V R) (e : W ≃ V) : Table W R where
  entry r a b := P.entry r (e a) (e b)
  covers a b := P.covers (e a) (e b)
  good r := {
    symm := fun _ _ => (P.good r).symm _ _
    gram := by
      intro a c
      rw [e.sum_comp (fun b => P.entry r (e a) b * conj (P.entry r (e c) b)),(P.good r).gram]
      simp
  }
  coeff := by
    intro a b c d
    rw [P.coeff,Fintype.card_congr e]
    simp [pair]

namespace Matching

open scoped Classical

variable {X : Type}

def mate (a : X × Bool) : X × Bool := (a.1,!a.2)

@[simp] theorem mate_mate (a : X × Bool) : mate (mate a) = a := by simp [mate]

theorem fixed_pair (a c : X × Bool) : pair a (mate a) c (mate c) = pick (a.1=c.1) := by
  rcases a with ⟨i,x⟩
  rcases c with ⟨j,y⟩
  cases x <;> cases y <;> simp [mate,pair]

theorem pair_left {a b c d : X × Bool} (h : mate a = b) (k : mate c ≠ d) :
    pair a b c d = 0 := by
  apply pair_zero
  subst b
  rintro (⟨hc,hd⟩|⟨hc,hd⟩)
  · subst c d
    exact k rfl
  subst c d
  exact k (mate_mate a)

variable [Fintype X]

def phaseAt (k : Fin (Fintype.card X)) (a : X) :=
  (root (Fintype.card X)^k.val)^(Fintype.equivFin X a).val

def matrix (k : Fin (Fintype.card X)) : Mat (X × Bool) :=
  fun a b => if mate a=b then phaseAt k a.1 else 0

def unitary (X : Type) [Fintype X] : Table (X × Bool) (Fin (Fintype.card X)) where
  entry := matrix
  covers a b := mate a=b
  good k := by
    constructor
    · intro a b
      by_cases h : mate a=b
      · subst b
        simp [matrix]
        rfl
      have hh : mate b ≠ a := by
        intro he
        subst a
        exact h (mate_mate b)
      simp [matrix,h,hh]
    intro a c
    rw [sum_eq_single (mate a)]
    · by_cases h : a=c
      · subst c
        simp only [matrix,↓reduceIte,pick_yes]
        exact ((unitRoot (Nat.ne_zero_of_lt k.isLt)).pow k.val).pow _
      have hh : mate c ≠ mate a := by
        intro he
        have := congrArg mate he
        rw [mate_mate,mate_mate] at this
        exact h this.symm
      simp [matrix,h,hh]
    · intro b _ hb
      simp [matrix,Ne.symm hb]
    simp
  coeff := by
    intro a b c d
    by_cases h : mate a=b
    · by_cases g : mate c=d
      · subst b d
        simp only [matrix,↓reduceIte,pick_yes,phaseAt]
        rw [harmonic (Fintype.equivFin X a.1).isLt (Fintype.equivFin X c.1).isLt,
          fixed_pair,Fintype.card_prod,Fintype.card_bool]
        have e : (Fintype.equivFin X a.1).val=(Fintype.equivFin X c.1).val ↔ a.1=c.1 :=
          Fin.val_inj.trans (Fintype.equivFin X).injective.eq_iff
        rw [e]
        push_cast
        ring
      simp [matrix,g,pair_left h g]
    simp [matrix,h]

end Matching

end WernerHolevo
