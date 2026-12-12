import SparseWH.Thin
import SparseWH.Ink

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Generalization of WernerHolevo.Painting to non-flat amplitude vectors. -/

variable {V W A B : Type} [Fintype V] [Fintype W]

structure Drawing (M : A → Tag) (edge : A → V × V) where
  chart : Chart V
  symm : ∀ a b, chart a b = chart b a
  gram : ∀ t z, UnitPhase z → ∀ a c,
    ∑ b, (chart a b).atPhase t z * conj ((chart c b).atPhase t z) = pick (a = c)
  source : ∀ a b, (chart a b).live → ∃ k, Same a b (edge k).1 (edge k).2 ∧
    (M k).fits (chart a b) ∧ 2 * (chart a b).inner (chart a b) = 1 + pick (a = b)

namespace Drawing

variable {M : A → Tag} {N : B → Tag} {edge : A → V × V} {link : B → W × W}
variable {d : ℕ}

theorem packet (P : Drawing M edge) (h : Assigned M (Fintype.card V)) :
    Valid P.chart (Fintype.card V) where
  symm := P.symm
  gram := P.gram
  bound := by
    intro a b ha
    obtain ⟨i,_,⟨he,_⟩,_⟩ := P.source a b ha
    rw [he]
    exact h.bound _
  weight := by
    intro a b ha
    obtain ⟨_,_,_,hu⟩ := P.source a b ha
    exact hu
  orth := by
    intro a b c d ha hc he hd
    obtain ⟨i,h₁,⟨e₁,f₁⟩,_⟩ := P.source a b ha
    obtain ⟨j,h₂,⟨e₂,f₂⟩,_⟩ := P.source c d hc
    have hij : i ≠ j := by
      intro hk
      subst j
      apply hd
      rcases h₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [Same]
    rw [e₁,e₂] at he
    exact Ink.orth f₁ f₂ (h.apart i j hij he)

def stack (P : Drawing M edge) (Q : Drawing N link) : Chart (V ⊕ W)
  | .inl a, .inl b => P.chart a b
  | .inr a, .inr b => Q.chart a b
  | _, _ => Slot.empty

def join (P : Drawing M edge) (Q : Drawing N link) :
    Drawing (Sum.elim M N) (Sum.elim
      (fun i => (Sum.inl (edge i).1, Sum.inl (edge i).2))
      (fun j => (Sum.inr (link j).1, Sum.inr (link j).2))) where
  chart := P.stack Q
  symm := by
    rintro (a|a) (b|b)
    · exact P.symm a b
    · rfl
    · rfl
    · exact Q.symm a b
  gram := by
    rintro t z hz (a|a) (c|c) <;>
      simp [Fintype.sum_sum_type, stack, P.gram t z hz, Q.gram t z hz]
  source := by
    rintro (a|a) (b|b) ha
    · obtain ⟨i,hi,he,hu⟩ := P.source a b ha
      exact ⟨.inl i, by simpa [Same] using hi, he, by simpa [stack] using hu⟩
    · exact (Slot.empty_dead ha).elim
    · exact (Slot.empty_dead ha).elim
    obtain ⟨i,hi,he,hu⟩ := Q.source a b ha
    exact ⟨.inr i, by simpa [Same] using hi, he, by simpa [stack] using hu⟩

theorem thin_join {P : Drawing M edge} {Q : Drawing N link} (hp : Thin d P.chart)
    (hq : Thin d Q.chart) : Thin d (P.join Q).chart := by
  rintro t (a|a)
  · simpa [join, stack, width, Fintype.sum_sum_type, Slot.empty] using hp t a
  simpa [join, stack, width, Fintype.sum_sum_type, Slot.empty] using hq t a

theorem slim (P : Drawing M edge) (h : Assigned M (Fintype.card V))
    (thin : Thin d P.chart)
    {E : V → V → Prop} (uses : ∀ a b, E a b → (P.chart a b).live) : Slim d E :=
  ⟨⟨P.chart,P.packet h⟩,thin,uses⟩

def flatTag (x : Mark) : Tag := ⟨x.freq,.flat x.angle⟩

def fromFlat {L : A → Mark} (P : Painting L edge) : Drawing (flatTag ∘ L) edge where
  chart := P.chart
  symm := P.symm
  gram := P.gram
  source := by
    intro a b h
    obtain ⟨i,u,hi,he,hu⟩ := P.source a b h
    rw [he]
    exact ⟨i,hi,⟨rfl,u,fun _ => rfl⟩,by rw [Mark.tint_weight,hu]⟩

end Drawing

end SparseWH
