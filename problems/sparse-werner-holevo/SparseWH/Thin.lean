import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {d n : ℕ} {V W : Type} [Fintype V] [Fintype W]

theorem width_le_card (f : V → ℂ) : width f ≤ Fintype.card V := by
  rw [width_card]
  exact card_filter_le _ _

theorem width_mono {f g : V → ℂ} (h : ∀ b, g b = 0 → f b = 0) : width f ≤ width g := by
  rw [width_card,width_card]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mt (h x) (mem_filter.mp hx).2⟩

theorem width_add (f g : V → ℂ) : width (f+g) ≤ width f + width g := by
  rw [width_card,width_card,width_card]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases hf : f x = 0
  · apply mem_union_right
    exact mem_filter.mpr ⟨mem_univ _, fun hg => (mem_filter.mp hx).2 (by simp [hf,hg])⟩
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hf⟩)

/-- The support bound holds separately on every layer. -/
def Thin (d : ℕ) (P : Chart V) : Prop :=
  ∀ t a, width (fun b => (P a b).amp t) ≤ d

namespace Thin

theorem entry {P : Packet V} (h : Thin d P.chart) (hn : Fintype.card V ≠ 0) (i) :
    Sparse d ((P.table hn).entry i) := by
  intro a
  refine le_trans (width_mono ?_) (h i.1 a)
  intro b hb
  change (P.chart a b).atPhase i.1 _ = 0
  rw [Slot.atPhase,hb,zero_mul]

theorem pull {P : Packet V} (h : Thin d P.chart) (e : W ≃ V) : Thin d (P.pull e).chart := by
  intro t a
  change width ((fun b => (P.chart (e a) b).amp t) ∘ e) ≤ d
  rw [width_comp]
  exact h _ _

theorem push {P : Packet V} (h : Thin d P.chart) (e : V ≃ W) : Thin d (P.push e).chart :=
  h.pull e.symm

theorem join {P : Packet V} {Q : Packet W} (h : Thin d P.chart) (k : Thin d Q.chart) :
    Thin d (P.join Q).chart := by
  rintro t (a|a)
  · simpa [Packet.join,Packet.block,width,Fintype.sum_sum_type,Slot.empty] using h t a
  simpa [Packet.join,Packet.block,width,Fintype.sum_sum_type,Slot.empty,Slot.bump] using k t a

end Thin

def Slim (d : ℕ) (E : V → V → Prop) : Prop :=
  ∃ P : Packet V, Thin d P.chart ∧ ∀ a b, E a b → P.covers a b

namespace Slim

variable {E : V → V → Prop} {F : W → W → Prop}

protected theorem along (g : Slim d E) (e : W ≃ V)
    (h : ∀ a b, F a b → E (e a) (e b)) : Slim d F := by
  obtain ⟨P,k,hP⟩ := g
  exact ⟨P.pull e, k.pull e, fun a b hab => hP _ _ (h a b hab)⟩

protected theorem join (g : Slim d E) (j : Slim d F) : Slim d (disjoint E F) := by
  obtain ⟨P,k,hP⟩ := g
  obtain ⟨Q,l,hQ⟩ := j
  refine ⟨P.join Q, k.join l, ?_⟩
  rintro (a|a) (b|b) h
  · exact hP a b h
  · exact False.elim h
  · exact False.elim h
  · exact hQ a b h

protected theorem empty [IsEmpty V] (E : V → V → Prop) : Slim d E := by
  obtain ⟨P,hP⟩ := Feasible.empty E
  exact ⟨P,fun _ a => isEmptyElim a,hP⟩

protected theorem many (g : Slim d E) (I : Type) [Fintype I] :
    Slim d (copies I E) := by
  refine Fintype.induction_empty_option (P := fun A f =>
    @Slim (A × V) (@instFintypeProd A V f _) d (copies A E)) ?_ ?_ ?_ I
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    apply ih.along (e.symm.prodCongr (Equiv.refl V))
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨h,h'⟩
    exact ⟨congrArg e.symm h,h'⟩
  · exact Slim.empty _
  · intro A _ ih
    let e : Option A × V ≃ (A × V) ⊕ V :=
      ((Equiv.optionEquivSumPUnit.{0,0} A).prodCongr (Equiv.refl V)).trans
        ((Equiv.sumProdDistrib A PUnit V).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd V)))
    apply (ih.join g).along e
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨h,h'⟩
    change i = j at h
    subst j
    cases i with
    | none => exact h'
    | some i => exact And.intro rfl h'

end Slim

end SparseWH
