import NextMoment.SplitCut

/-! The lift alternative for the surviving splits. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

theorem site_some (f : Option V → I) (hn : i ∉ L) (v : V) :
    site u L i (f ∘ some) (f none) v = f (some v) := by simp [site,hn]

theorem site_none (f : Option V → I) (hi : i ∈ L) (v : V) :
    site u L i (f ∘ some) (f none) v = f (redirect u v) := by
  by_cases e : v = u <;> simp [site,redirect,e,hi]

theorem split_lift_iff (hd : Disjoint D L) (f : Option V → I) :
    (G.double u).Section (ordinarySet D L) f ↔
      G.Lift (D ∪ L) u L (f ∘ some) (f none) := by
  constructor
  · intro h
    refine ⟨h.1,fun i hi => ?_⟩
    rcases mem_union.mp hi with hi|hi
    · rw [site_some _ (disjoint_left.mp hd hi),site_some _ (disjoint_left.mp hd hi)]
      exact h.2 _ (primary_mem.mpr hi)
    · rw [site_none _ hi,site_none _ hi]
      exact h.2 _ (extra_mem.mpr hi)
  · intro h
    refine ⟨h.root,fun k hk => ?_⟩
    rcases ordinary_cases hk with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · have he := h.edges i (mem_union_left _ hi)
      rw [site_some _ (disjoint_left.mp hd hi),site_some _ (disjoint_left.mp hd hi)] at he
      exact he
    · have he := h.edges i (mem_union_right _ hi)
      rw [site_none _ hi,site_none _ hi] at he
      exact he

theorem survives_iff (h : G.Failed U (D ∪ L)) (hu : u ∈ U) (hs : L ⊆ G.star A u)
    (hd : Disjoint D L) :
    G.Survives (D ∪ L) u L ↔ ¬ (G.double u).Failed (twice U) (ordinarySet D L) := by
  constructor
  · rintro (⟨p,hp⟩|⟨f,z,hf⟩) hn
    · exact cut_not_conn hu hs hd hp hn.conn
    · exact hn.clash (fun v => v.elim z f) ((split_lift_iff hd _).mpr hf)
  · intro hn
    by_cases hc : (G.double u).Conn (twice U) (ordinarySet D L)
    · suffices ∃ f, (G.double u).Section (ordinarySet D L) f by
        obtain ⟨f,hf⟩ := this
        exact Or.inr ⟨_,_,(split_lift_iff hd f).mp hf⟩
      by_contra! hno
      exact hn ⟨some_twice.mpr h.root,(double_on hu h.edges).mono (subset_insert ..),hc,hno⟩
    · exact Or.inl (not_conn_cut h.conn hu hs hd hc)

end Cover
end
end NextMoment
