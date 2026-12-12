import SparseWH.Duplex

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

def marked (a b : Option X) : Prop := a.isSome ∧ b.isSome

omit [Fintype V] in
theorem core_sum (a b c d : Site V) :
    core true (tag a) (tag b) (tag c) (tag d) +
    core false (tag a) (tag b) (tag c) (tag d) =
      3 * pick (marked (tag a) (tag b)) * pair a b c d := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d <;>
    simp [core,corner,tag,marked,pair]
  have he := Qutrit.coeff a b c d
  simp only [Qutrit.sumAt,Fintype.sum_bool,sum_add_distrib,pair,mul_add] at he ⊢
  exact he

def mark (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem mark_cast (p : Prop) : (mark p : ℂ) = pick p := by
  by_cases h : p <;> simp [h,mark]

variable (P : Light V) (E : Bool → W ≃ Site V) (same : ∀ a, tag (E true a) = tag (E false a))

include same in
def batch : Batch W (Bool × X × K V) where
  entry i x y := Tone.M P i.1 i.2.1 i.2.2 (E i.1 x) (E i.1 y)
  good i := by
    constructor
    · exact fun _ _ => (Tone.good P _ _ _).symm _ _
    intro x z
    let M := Tone.M P i.1 i.2.1 i.2.2
    rw [(E i.1).sum_comp (fun y => M (E i.1 x) y * conj (M (E i.1 z) y))]
    simp only [M,(Tone.good P _ _ _).gram,Equiv.apply_eq_iff_eq]
  thin i x := by
    change width ((Tone.M P i.1 i.2.1 i.2.2 (E i.1 x)) ∘ E i.1) ≤ 2
    rw [width_comp]
    exact Tone.thin P _ _ _ _
  mult a b :=
    mark (marked (tag (E false a)) (tag (E false b))) +
      mark (Tone.hit P (E true a) (E true b)) + mark (Tone.hit P (E false a) (E false b))
  coeff a b c d := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,mul_add,Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    dsimp only
    rw [Tone.coeff,Tone.coeff]
    have hc : Fintype.card W = 3 * length V := by
      rw [Fintype.card_congr (E true)]
      simp [Site,X,length]
      ring
    simp only [same,hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,mark_cast]
    have hp (t : Bool) : pair (E t a) (E t b) (E t c) (E t d) = pair a b c d := by simp [pair]
    have he := core_sum (E false a) (E false b) (E false c) (E false d)
    rw [hp,hp]
    rw [hp] at he
    linear_combination ((Fintype.card V : ℂ)+1) * he

theorem batch_card (E : W ≃ Site V) :
    Fintype.card (Bool × X × K V) = 2 * Fintype.card W := by
  rw [Fintype.card_congr E]
  simp [Site,X,K,length]
  ring

end Triad

end SparseWH
