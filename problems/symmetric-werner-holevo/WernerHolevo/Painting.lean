import WernerHolevo.Inks

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V W A B : Type} [Fintype V] [Fintype W]

/-- Every painted edge points to one of the designated unordered edges. -/
structure Painting (M : A → Mark) (edge : A → V × V) where
  chart : Chart V
  symm : ∀ a b, chart a b = chart b a
  gram : ∀ t z, UnitPhase z → ∀ a c,
    ∑ b, (chart a b).atPhase t z * conj ((chart c b).atPhase t z) = pick (a = c)
  source : ∀ a b, (chart a b).live → ∃ k u, Same a b (edge k).1 (edge k).2 ∧
    chart a b = (M k).tint u ∧ 4 * (u * conj u) = 1 + pick (a = b)

namespace Painting

variable {M : A → Mark} {N : B → Mark} {edge : A → V × V} {link : B → W × W}

theorem packet (P : Painting M edge) (h : Allocation M (Fintype.card V)) :
    Valid P.chart (Fintype.card V) where
  symm := P.symm
  gram := P.gram
  bound := by
    intro a b ha
    obtain ⟨i,u,_,he,_⟩ := P.source a b ha
    rw [he]
    exact h.bound _
  weight := by
    intro a b ha
    obtain ⟨i,u,_,he,hu⟩ := P.source a b ha
    rw [he, Mark.tint_weight, hu]
  orth := by
    intro a b c d ha hc he hd
    obtain ⟨i,u,h₁,e₁,_⟩ := P.source a b ha
    obtain ⟨j,v,h₂,e₂,_⟩ := P.source c d hc
    have hij : i ≠ j := by
      intro hk
      subst j
      apply hd
      rcases h₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [Same]
    rw [e₁,e₂] at he ⊢
    exact Mark.tint_orth (h.apart i j hij he) u v

def stack (P : Painting M edge) (Q : Painting N link) : Chart (V ⊕ W)
  | .inl a, .inl b => P.chart a b
  | .inr a, .inr b => Q.chart a b
  | _, _ => Slot.empty

def join (P : Painting M edge) (Q : Painting N link) :
    Painting (Sum.elim M N) (Sum.elim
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
    · obtain ⟨i,u,hi,he,hu⟩ := P.source a b ha
      exact ⟨.inl i,u, by simpa [Same] using hi, he, by simpa using hu⟩
    · exact (Slot.empty_dead ha).elim
    · exact (Slot.empty_dead ha).elim
    obtain ⟨i,u,hi,he,hu⟩ := Q.source a b ha
    exact ⟨.inr i,u, by simpa [Same] using hi, he, by simpa using hu⟩

theorem feasible (P : Painting M edge) (h : Allocation M (Fintype.card V))
    {E : V → V → Prop} (uses : ∀ a b, E a b → (P.chart a b).live) : Feasible E :=
  ⟨⟨P.chart,P.packet h⟩,uses⟩

end Painting

end WernerHolevo
