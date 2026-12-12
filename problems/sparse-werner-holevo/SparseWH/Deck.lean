import SparseWH.Pairing

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

namespace Pairing

variable {Y : Type}

def linked (R : Route Y) := disjoint (@Adjacent R.k) R.rest.link

abbrev Nodes (R : Route Y) := Fin R.k ⊕ R.rest.Y

def here (R : Route Y) : Bool ⊕ Nodes R → Y :=
  Sum.elim R.hole (Sum.elim R.path R.rest.site)

variable [Fintype Y]

def deck {R : Route Y} (h : R.Full) : Bool ⊕ Nodes R ≃ Y :=
  Equiv.ofBijective (here R) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro y
      rcases h.spreads y with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr (.inl i),rfl⟩
      exact ⟨.inr (.inr i),rfl⟩
    simp [Nodes,← Nat.add_assoc,h.amount])

variable {R : Route Y} (P : Pairing (linked R)) (h : R.Full)

def byLayer (t : Bool) (x : Y) :=
  deck h (Sum.map id (P.mate t) ((deck h).symm x))

theorem invLayer (t) : Function.Involutive (byLayer P h t) := by
  intro x
  obtain ⟨z,rfl⟩ := (deck h).surjective x
  cases z with
  | inl a => simp [byLayer]
  | inr a => simp [byLayer,P.inv t a]

theorem fixed (t x) : byLayer P h t x=x ↔ ∃ b, R.hole b=x := by
  obtain ⟨z,rfl⟩ := (deck h).surjective x
  cases z with
  | inl b => exact iff_of_true (by simp [byLayer]) ⟨b,rfl⟩
  | inr a =>
    apply iff_of_false
    · simp [byLayer,P.free]
    rintro ⟨b,hb⟩
    have := (deck h).injective (show deck h (.inl b) = _ from hb)
    contradiction

theorem meetsLayer {x y : Y} (hxy : R.edge x y) : ∃ t, byLayer P h t x=y := by
  have hh (i j : Nodes R) (he : linked R i j) :
      ∃ t, byLayer P h t (deck h (.inr i))=deck h (.inr j) := by
    obtain ⟨t,ht⟩ := P.meets _ _ he
    exact ⟨t,by simp [byLayer,ht]⟩
  rcases hxy with ⟨i,j,hij,rfl,rfl⟩|⟨i,j,hij,rfl,rfl⟩
  · exact hh (.inl i) (.inl j) hij
  exact hh (.inr i) (.inr j) hij

end Pairing

open Pairing

variable {I : Type} [Fintype I]

def frame {R : I → Route (Points I)} (h : Schedule R)
    (P : ∀ i, Pairing (linked (R i))) : Frame (Prod.fst : Points I → I) where
  mate q := byLayer (P q.1) (h.full q.1) q.2
  inv q := invLayer (P q.1) (h.full q.1) q.2
  fixed := by
    rintro ⟨i,t⟩ ⟨j,b⟩
    simp [Pairing.fixed,h.hole]
    exact eq_comm
  meet := by
    intro x y he
    obtain ⟨i,hi⟩ := h.all x y he
    rcases hi with h'|h'
    · obtain ⟨t,ht⟩ := meetsLayer (P i) (h.full i) h'
      exact ⟨(i,t),ht⟩
    obtain ⟨t,ht⟩ := meetsLayer (P i) (h.full i) h'
    exact ⟨(i,t),ht ▸ invLayer (P i) (h.full i) t y⟩

end Triad

end SparseWH
