import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A finite graph may have parallel, individually named edges. A permutation
is attached to the indicated orientation. Connectivity is defined by cuts
on a chosen finite vertex set. -/

namespace NextMoment

structure Cover (V E I : Type*) where
  l : E → V
  r : E → V
  loopless : ∀ i, l i ≠ r i
  lift : E → Equiv.Perm I
  a : V
  x : I

noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (G) in
def On (U : Finset V) (D : Finset E) :=
  ∀ i ∈ D, G.l i ∈ U ∧ G.r i ∈ U

variable (G) in
def Conn (U : Finset V) (D : Finset E) :=
  ∀ p : V → Prop, (∀ i ∈ D, p (G.l i) ↔ p (G.r i)) → ∀ v ∈ U, p G.a ↔ p v

variable (G) in
def Section (D : Finset E) (f : V → I) :=
  f G.a = G.x ∧ ∀ i ∈ D, f (G.r i) = G.lift i (f (G.l i))

structure Failed (G : Cover V E I) (U : Finset V) (D : Finset E) : Prop where
  root : G.a ∈ U
  edges : G.On U D
  conn : G.Conn U D
  clash : ∀ f, ¬ G.Section D f

variable (G) in
def Minimum (U : Finset V) :=
  ∀ ⦃W : Finset V⦄, W.card < U.card → ∀ L, ¬ G.Failed W L

variable (G) in
def Touch (u : V) (i : E) := G.l i = u ∨ G.r i = u

instance (G : Cover V E I) (v : V) : DecidablePred (G.Touch v) :=
  fun i => inferInstanceAs (Decidable (G.l i = v ∨ G.r i = v))

variable (G) in
def star (D : Finset E) (u : V) := D.filter (G.Touch u)

theorem mem_star : e ∈ G.star D u ↔ e ∈ D ∧ G.Touch u e := mem_filter

theorem star_sub : G.star D u ⊆ D := filter_subset _ _

theorem star_mono (h : L ⊆ D) : G.star L u ⊆ G.star D u :=
  fun _ hs => mem_star.mpr ⟨h (mem_star.mp hs).1,(mem_star.mp hs).2⟩

theorem On.mono (h : G.On U D) (hs : L ⊆ D) : G.On U L := fun i hi => h i (hs hi)

theorem Conn.mono (h : G.Conn U L) (hs : L ⊆ D) : G.Conn U D :=
  fun p hp => h p (fun i hi => hp i (hs hi))

theorem Section.mono {f : V → I} (h : G.Section D f) (hs : L ⊆ D) :
    G.Section L f := ⟨h.1,fun i hi => h.2 i (hs hi)⟩

theorem Failed.enlarge (h : G.Failed U L) (hs : L ⊆ D) (hd : G.On U D) :
    G.Failed U D :=
  ⟨h.root,hd,h.conn.mono hs,fun f hf => h.clash f (hf.mono hs)⟩

theorem Conn.unique (h : G.Conn U D) {f g : V → I}
    (hf : G.Section D f) (hg : G.Section D g) : ∀ v ∈ U, f v = g v := by
  intro v hv
  suffices hh : ∀ i ∈ D, f (G.l i) = g (G.l i) ↔ f (G.r i) = g (G.r i) from
    (h (fun t => f t = g t) hh v hv).mp (hf.1.trans hg.1.symm)
  intro i hi
  rw [hf.2 i hi,hg.2 i hi,(G.lift i).injective.eq_iff]

theorem Minimum.solve (h : G.Minimum U) (hc : W.card < U.card)
    (ha : G.a ∈ W) (ho : G.On W D) (hg : G.Conn W D) : ∃ f, G.Section D f := by
  by_contra! hbad
  exact h hc D ⟨ha,ho,hg,hbad⟩

theorem Failed.large (h : G.Failed U D) (v : V) : ∃ w ∈ U, w ≠ v := by
  by_contra! hc
  apply h.clash (fun _ => G.x)
  refine ⟨rfl,fun i hi => ?_⟩
  exact False.elim (G.loopless i ((hc _ (h.edges i hi).1).trans (hc _ (h.edges i hi).2).symm))

theorem Failed.touched (h : G.Failed U D) (hu : u ∈ U) : (G.star D u).Nonempty := by
  by_contra ht
  have hh : ∀ i ∈ D, G.l i = u ↔ G.r i = u := by
    intro i hi
    constructor
    · exact fun hl => False.elim (ht ⟨i,mem_star.mpr ⟨hi,Or.inl hl⟩⟩)
    · exact fun hr => False.elim (ht ⟨i,mem_star.mpr ⟨hi,Or.inr hr⟩⟩)
  obtain ⟨w,hw,hn⟩ := h.large u
  exact hn ((h.conn (· = u) hh w hw).mp ((h.conn (· = u) hh u hu).mpr rfl))

end Cover
end
end NextMoment
