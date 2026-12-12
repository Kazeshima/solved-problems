import MaximizerStructure.Replaying

/-!
The lift embeds the old states in the new states. One extra state
appears just when f and the new receiver have both been seen in the
old run and f has yet to be restored in the new run.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

/-- Every receiver has at least one bidder by the time the market stops. -/
theorem Terminal.covered (ht : I.Terminal T) (t : Agent n) :
    t ∈ T.image Prod.snd := by
  have hc := ht.held_card
  rw [held_size] at hc
  have he : T.image Prod.snd = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simpa using hc.ge)
  rw [he]
  exact mem_univ _

namespace Move
variable (m : I.Move T f g)
include m

theorem unused (hx : I.Reach X) : g ∉ X := fun h => m.absent (m.stop.contains hx h)

theorem inj : Set.InjOn (lift f g) (↑I.states : Set (History n)) := by
  intro X hx Y hy heq
  have he := congrArg (fun Z : History n => Z.image (shadow g f)) heq
  exact (decode_lift f (m.unused (mem_states.mp hx))).symm.trans
    (he.trans (decode_lift f (m.unused (mem_states.mp hy))))

theorem outside (hy : I.Reach Y) (hb : both f g Y) :
    lower f g Y ∉ I.states.image (lift f g) := by
  intro h
  obtain ⟨X,hx,he⟩ := mem_image.mp h
  have he' : X = Y := (decode_lift f (m.unused (mem_states.mp hx))).symm.trans
    ((congrArg (fun Z : History n => Z.image (shadow g f)) he).trans
      (decode_lower f (m.unused hy)))
  subst X
  rw [lift,if_pos hb] at he
  exact not_lower _ m.ne (he ▸ mem_insert_self _ _)

theorem both_stop : both f g T := ⟨held_subset m.win,m.stop.covered _⟩

variable (safe : ¬ I.EssentialBefore f g.2)
include safe

theorem growth : I.states.card < (I.insertOffer f g).states.card := by
  rw [← card_image_of_injOn m.inj]
  apply card_lt_card
  constructor
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact mem_states.mpr (m.lifted safe (mem_states.mp hx))
  · obtain ⟨Y,hy,hb,hr⟩ := m.extra safe m.stop.reach m.both_stop
    exact fun h => m.outside hy hb (h (mem_states.mpr hr))

/-- The extra offer is the only change in the terminal history. -/
theorem terminal : (I.insertOffer f g).Terminal (insert g T) := by
  have h := m.lifted safe m.stop.reach
  rw [resolve_lift _ _ m.both_stop.1 m.both_stop.2] at h
  apply h.terminal_of_covered
  intro t
  exact mem_image.mp (image_subset_image (subset_insert g T) (m.stop.covered t))

/-- The terminal matching is preserved as well. -/
theorem matching :
    (I.insertOffer f g).held (insert g T) = I.held T := by
  apply eq_of_subset_of_card_le _ (by rw [(m.terminal safe).held_card,m.stop.held_card])
  intro a ha
  obtain ⟨ha,hbest⟩ := mem_held.mp ha
  rcases mem_insert.mp ha with he | ha
  · subst a
    obtain ⟨b,hb,hbg⟩ := mem_image.mp (m.stop.covered g.2)
    exact False.elim (hbest ⟨b,mem_insert_of_mem hb,m.beats_inserted hb hbg⟩)
  · refine mem_held.mpr ⟨ha,?_⟩
    rintro ⟨b,hb,hba⟩
    exact hbest ⟨b,mem_insert_of_mem hb,m.beats hb ha hba⟩

end Move
end StableMatching.Market
