import SparseWH.Grid

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

def Gives (k : ℕ) (E : V → V → Prop) : Prop :=
  ∃ (R : Type) (_ : Fintype R), ∃ P : Batch V R,
    Fintype.card R = k*Fintype.card V ∧ (∀ x y, E x y → 1 ≤ P.mult x y)

def twins (G : Bool → Grid V) := ∀ a, (G true).hole a = (G false).hole a

theorem single_row (G : Grid V) (hn : Fintype.card V ≠ 0) : Gives 1 (G.see false) := by
  obtain ⟨P,hP⟩ := G.single
  refine ⟨_,_,Batch.exactOne (P.table hn) (P.thin hn),by simp,?_⟩
  intro x y he
  simp [Batch.exactOne,Light.table,hP x y he]

theorem double_row {m : ℕ} (hn : Fintype.card V=12*m+3)
    {G : Bool → Grid V} (he : twins G) :
    Gives 2 (fun a b => ∃ t, (G t).see true a b) := by
  obtain ⟨P,hP⟩ := Blocks.single.many (Fin m)
  let e (t : Bool) := Fintype.equivOfCardEq ((G t).size hn)
  let E (t : Bool) := (G t).order3 (e t)
  have he' (a) : tag (E true a) = tag (E false a) := by
    rw [show tag (E true a) = _ from (G true).label3 (e true) a,
      show tag (E false a) = _ from (G false).label3 (e false) a]
    exact he a
  refine ⟨_,_,batch P E he',batch_card (E false),?_⟩
  rintro a b ⟨t,h⟩
  change 1 ≤ mark (marked (tag (E false a)) (tag (E false b))) +
    mark (Tone.hit P (E true a) (E true b)) + mark (Tone.hit P (E false a) (E false b))
  have g : mark (marked (tag (E false a)) (tag (E false b))) =
      mark (marked ((G t).hole a) ((G t).hole b)) := by
    simp only [E,Grid.label3]
    cases t
    · rfl
    rw [he,he]
  rw [g]
  rcases (G t).see3 (e t) a b P hP h with hm|hh
  · rw [show mark _ = 1 from if_pos hm]
    omega
  have hh' : mark (Tone.hit P (E t a) (E t b)) = 1 := if_pos hh
  cases t <;> omega

theorem all_rows {k : I → ℕ} {E : I → V → V → Prop}
    (h : ∀ i, Gives (k i) (E i))
    (cover : ∀ a b, ∃ i, E i a b)
    (hc : 2 * ∑ i, k i = Fintype.card V + 1) :
    Witness V 2 := by
  unfold Gives at h
  choose R hf P hP hk using h
  letI : ∀ i, Fintype (R i) := hf
  apply (Batch.many P).complete
  · intro a b
    obtain ⟨i,hi⟩ := cover a b
    exact (hk i a b hi).trans (Batch.include_one P i a b)
  rw [Fintype.card_sigma]
  simp_rw [hP]
  rw [← sum_mul,← mul_assoc,hc,mul_comm]

end Triad

end SparseWH
