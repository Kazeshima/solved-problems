import NextMoment.Separation

/-! Two copies of a vertex, specified by a subset of its incidences. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {S T : Finset E} {p q : V → Prop} {f g : V → I} {z z' : I}

/-- For an incident edge in S use the extra copy of u. -/
def site (u : V) (S : Finset E) (i : E) (f : V → I) (z : I) (v : V) :=
  if v = u ∧ i ∈ S then z else f v

/-- A disconnected split has a two-colouring constant along all split
edges and different on the copies. Give the component of the root
colour false. Switching to the second copy flips the colour. -/
structure Cut (G : Cover V E I) (D S : Finset E) (p : V → Prop) : Prop where
  root : ¬ p G.a
  edges : ∀ i ∈ D, (p (G.l i) ↔ p (G.r i)) ↔ i ∉ S

structure Lift (G : Cover V E I) (D : Finset E) (u : V) (S : Finset E)
    (f : V → I) (z : I) : Prop where
  root : f G.a = G.x
  edges : ∀ i ∈ D,
    site u S i f z (G.r i) = G.lift i (site u S i f z (G.l i))

def Survives (G : Cover V E I) (D : Finset E) (u : V) (S : Finset E) :=
  (∃ p, G.Cut D S p) ∨ ∃ f z, G.Lift D u S f z

open scoped Classical in
def options (G : Cover V E I) (D : Finset E) (u : V) :=
  (G.star D u).powerset.filter (G.Survives D u)

theorem mem_options :
    S ∈ G.options D u ↔ S ⊆ G.star D u ∧ G.Survives D u S := by
  classical
  simp [options]

theorem Cut.restrict (h : G.Cut D S p) (hsub : L ⊆ D)
    (he : ∀ i ∈ L, i ∈ T ↔ i ∈ S) : G.Cut L T p :=
  ⟨h.root,fun i hi => (h.edges i (hsub hi)).trans (not_congr (he i hi).symm)⟩

theorem Lift.restrict (h : G.Lift D u S f z) (hsub : L ⊆ D)
    (he : ∀ i ∈ L, i ∈ T ↔ i ∈ S) : G.Lift L u T f z := by
  refine ⟨h.root,fun i hi => ?_⟩
  simpa only [site,he i hi] using h.edges i (hsub hi)

theorem Survives.restrict (h : G.Survives D u S) (hsub : L ⊆ D)
    (he : ∀ i ∈ L, i ∈ T ↔ i ∈ S) : G.Survives L u T := by
  rcases h with ⟨p,hp⟩ | ⟨f,z,hf⟩
  · exact Or.inl ⟨p,hp.restrict hsub he⟩
  · exact Or.inr ⟨f,z,hf.restrict hsub he⟩

theorem Lift.ne (h : G.Lift D u S f z) (hd : G.Failed U D) : f u ≠ z := by
  rintro rfl
  have same (i : E) (v : V) : site u S i f (f u) v = f v := by
    unfold site
    split
    · rename_i h
      rw [h.1]
    · rfl
  apply hd.clash f
  exact ⟨h.root,fun i hi => by simpa only [same] using h.edges i hi⟩

theorem Cut.unique (h : G.Cut D S p) (h' : G.Cut D S q)
    (hc : G.Conn U D) : ∀ v ∈ U, p v ↔ q v := by
  intro v hv
  have edges : ∀ i ∈ D, (p (G.l i) ↔ q (G.l i)) ↔ (p (G.r i) ↔ q (G.r i)) := by
    intro i hi
    have hh := (h.edges i hi).trans (h'.edges i hi).symm
    tauto
  exact (hc (fun v => p v ↔ q v) edges v hv).mp (iff_of_false h.root h'.root)

theorem Cut.apart (h : G.Cut D S p) (hs : S ⊆ G.star D u) :
    G.Apart D u p := by
  intro i hi hl hr
  apply (h.edges i hi).mpr
  intro hS
  exact (mem_star.mp (hs hS)).2.elim hl hr

theorem Cut.wing (h : G.Cut D S p) (hs : S ⊆ G.star D u)
    (hl : G.Lift D u S f z) (hd : G.Failed U D) :
    G.Branch U D u (fun v => v ≠ u ∧ p v) := by
  refine ⟨fun i hi h1 h2 => ?_,fun hn => hn.1 rfl,fun hn => h.root hn.2,?_⟩
  · exact and_congr (iff_of_true h1 h2) (h.apart hs i hi h1 h2)
  · classical
    apply Classical.byContradiction
    intro hnexist
    have hno (v : V) (hv : v ∈ U) (hne : v ≠ u) : ¬p v :=
      fun hp => hnexist ⟨v,hv,hne,hp⟩
    let g (v : V) := if p v then z else f v
    have same (i : E) (hi : i ∈ D) (v : V) (hv : v ∈ U)
        (he : v = G.l i ∨ v = G.r i) :
        g v = site u S i f z v := by
      by_cases hne : v = u
      · have mem : i ∈ S ↔ p v := by
          have t := h.edges i hi
          rcases he with rfl|rfl
          · have hn := hno _ (hd.edges i hi).2 ((G.loopless i).symm.trans_eq hne)
            simp only [hn,iff_false,false_iff] at t
            exact not_iff_not.mp t.symm
          · have hn := hno _ (hd.edges i hi).1 ((G.loopless i).trans_eq hne)
            simp only [hn,iff_false,false_iff] at t
            exact not_iff_not.mp t.symm
        simp only [g,site,hne,true_and,mem]
      · simp [g,site,hno v hv hne,hne]
    apply hd.clash g
    refine ⟨by simp [g,h.root,hl.root],fun i hi => ?_⟩
    rw [same _ hi _ (hd.edges i hi).1 (Or.inl rfl),
        same _ hi _ (hd.edges i hi).2 (Or.inr rfl)]
    exact hl.edges i hi

end Cover
end
end NextMoment
