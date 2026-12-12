import NextMoment.Fork

/-! A maximum of two possible splits with both continuations. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {S T : Finset E}

def Double (G : Cover V E I) (D : Finset E) (u : V) (b : Prop) (S : Finset E) :=
  S ⊆ G.star D u ∧ (∃ p, G.Cut D S p ∧ (p u ↔ b)) ∧ ∃ f z, G.Lift D u S f z

theorem Double.eq (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U)
    {b : Prop} (x : G.Double D u b S) (y : G.Double D u b T) : S = T := by
  obtain ⟨hs,⟨p,hp,ep⟩,f,z,hf⟩ := x
  obtain ⟨ht,⟨q,hq,eq⟩,g,w,hg⟩ := y
  have b1 := hp.wing hs hf h
  have b2 := hq.wing ht hg h
  have hh (v : V) (hv : v ∈ U) : p v ↔ q v := by
    by_cases hn : v = u
    · rw [hn,ep,eq]
    · exact ⟨fun t => (b1.le b2 h hm hu v hv ⟨hn,t⟩).2,
         fun t => (b2.le b1 h hm hu v hv ⟨hn,t⟩).2⟩
  ext i
  by_cases hi : i ∈ D
  · have ee := iff_congr (hh _ (h.edges i hi).1) (hh _ (h.edges i hi).2)
    exact not_iff_not.mp ((hp.edges i hi).symm.trans (ee.trans (hq.edges i hi)))
  · exact iff_of_false (fun h => hi (mem_star.mp (hs h)).1) (fun h => hi (mem_star.mp (ht h)).1)

def factor (G : Cover V E I) (u : V) : ℕ := if u = G.a then 2 else 1

theorem factor_pos : 0 < G.factor u := by unfold factor; split <;> decide

theorem fork_count (h : G.Failed U D) (hm : G.Minimum U) (hu : u ∈ U)
    (he : e ∉ D) (ht : G.Touch u e) (ho : G.l e ∈ U ∧ G.r e ∈ U)
    (R : Finset (Finset E))
    (rs : R ⊆ G.options D u)
    (hh : ∀ S ∈ R, S ∈ G.options (insert e D) u ∧ insert e S ∈ G.options (insert e D) u) :
    G.factor u * R.card ≤ 2 := by
  classical
  have both (S) (hs : S ∈ R) := fork h hu he ht ho (mem_options.mp (rs hs)).1
    (mem_options.mp (hh S hs).1).2 (mem_options.mp (hh S hs).2).2
  have alone (b : Prop) : (R.filter (G.Double D u b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hS T hT
    exact Double.eq h hm hu (mem_filter.mp hS).2 (mem_filter.mp hT).2
  unfold factor
  split
  next hau =>
    have sub : R ⊆ R.filter (G.Double D u False) := by
      intro S hS
      obtain ⟨⟨p,hp⟩,hl⟩ := both S hS
      exact mem_filter.mpr ⟨hS,(mem_options.mp (rs hS)).1,⟨p,hp,iff_of_false
        (by rw [hau]; exact hp.root) (fun hh => hh)⟩,hl⟩
    have := (card_le_card sub).trans (alone False)
    omega
  next =>
    have sub : R ⊆ R.filter (G.Double D u True) ∪ R.filter (G.Double D u False) := by
      intro S hS
      obtain ⟨⟨p,hp⟩,hl⟩ := both S hS
      by_cases hx : p u
      · exact mem_union_left _ (mem_filter.mpr
          ⟨hS,(mem_options.mp (rs hS)).1,⟨p,hp,iff_of_true hx trivial⟩,hl⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hS,(mem_options.mp (rs hS)).1,⟨p,hp,iff_of_false hx id⟩,hl⟩)
    have cx := (card_le_card sub).trans (card_union_le _ _)
    have c0 := alone True
    have c1 := alone False
    omega

end Cover
end
end NextMoment
