import MaximizerStructure.Preservation

/-!
The other case. If the vacancy is the inserted target, the new bid
wins there and the old final bid cannot be made. The remaining
terminal history is exactly the greatest old history omitting f.
The loss in state count is strict.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {T U X : History n} {f g : Event n}

variable (m : I.Move T f g)
include m

theorem inserted (hu : (I.insertOffer f g).Terminal U) : g ∈ U := by
  obtain ⟨Y,hy,_,hn,hr⟩ := m.stop.reach.before (held_subset m.win)
  have hy' := m.replay_without hy hn
  have hh := m.ready (held_subset m.win) hr (m.stop.contains hy) Subset.rfl
  rw [shadow,if_pos rfl] at hh
  exact hu.closed (hh.mono (hu.contains hy'))

theorem impossible (hv : I.Vacant f.1 g.2) (hx : (I.insertOffer f g).Reach X) :
    f ∉ X := by
  intro hf
  obtain ⟨Y,hy,_,hn,hr⟩ := hx.before hf
  obtain ⟨_,b,hb,hbg⟩ := hr g (m.earlier_win.mpr (.inl rfl))
  have hne : b ≠ g := fun he => hbg.2.ne (congrArg (I.insertOffer f g).keep he.symm)
  have ht : g.2 ∈ (Y.erase g).image Prod.snd :=
    mem_image.mpr ⟨b,mem_erase.mpr ⟨hne,hb⟩,hbg.1⟩
  have hm := hv.forces m.stop (held_subset m.win) (m.reverse_tail hy hn) ht
  exact hn (mem_erase.mp hm).2

theorem truncated (hv : I.Vacant f.1 g.2) (hu : (I.insertOffer f g).Terminal U) :
    I.Reach (U.erase g) ∧ f ∉ U.erase g ∧
    ∀ X, I.Reach X → f ∉ X → X ⊆ U.erase g := by
  have hn := m.impossible hv hu.reach
  refine ⟨m.reverse_tail hu.reach hn,fun h => hn (mem_erase.mp h).2,?_⟩
  intro X hx hf a ha
  exact mem_erase.mpr ⟨fun he => m.unused hx (he ▸ ha),hu.contains (m.replay_without hx hf) ha⟩

theorem new_winner (hv : I.Vacant f.1 g.2) (hu : (I.insertOffer f g).Terminal U) :
    g ∈ (I.insertOffer f g).held U := by
  refine mem_held.mpr ⟨m.inserted hu,?_⟩
  rintro ⟨b,hb,hbg⟩
  have hne : b ≠ g := fun he => hbg.2.ne (congrArg (I.insertOffer f g).keep he.symm)
  have ht : g.2 ∈ (U.erase g).image Prod.snd :=
    mem_image.mpr ⟨b,mem_erase.mpr ⟨hne,hb⟩,hbg.1⟩
  obtain ⟨hr,hn,_⟩ := m.truncated hv hu
  exact hn (hv.forces m.stop (held_subset m.win) hr ht)

theorem damages (hv : I.Vacant f.1 g.2) :
    (I.insertOffer f g).states.card < I.states.card := by
  have hb : (I.states.filter (bonus I f g)) = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => m.bonus_iff.mp h hv)
  have hs : I.states.filter (survives I f g) ⊂ I.states :=
    ⟨filter_subset _ _,fun h =>
      m.occupied_iff.mpr (mem_filter.mp (h (mem_states.mpr m.stop.reach))).2 hv⟩
  rw [m.exact_count,hb,card_empty,add_zero]
  exact card_lt_card hs

theorem matching_iff (hu : (I.insertOffer f g).Terminal U) :
    (I.insertOffer f g).held U = I.held T ↔ ¬ I.Vacant f.1 g.2 := by
  constructor
  · intro h hv
    have hg := m.new_winner hv hu
    rw [h] at hg
    exact m.absent (held_subset hg)
  · intro hn
    obtain ⟨ht,hh⟩ := m.preserved hn
    rwa [hu.unique ht]

end StableMatching.Market.Move
