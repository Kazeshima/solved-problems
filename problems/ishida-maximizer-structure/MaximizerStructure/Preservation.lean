import MaximizerStructure.Vacancy

/-!
The insertion has a bonus exactly when the new receiver is
occupied after deleting the proposer. In that case the terminal
matching is unchanged, and the new offer is the only change
in the terminal set.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {T U X : History n} {f g : Event n}

variable (m : I.Move T f g)
include m

theorem occupied_iff :
    ¬ I.Vacant f.1 g.2 ↔ survives I f g T := by
  constructor
  · intro hn
    let V := I.run (univ.erase f.1)
    have hv : I.Reach V := (I.run_stopped _).reach
    refine .inr ⟨V,hv,?_,not_not.mp hn⟩
    intro a ha
    exact mem_erase.mpr ⟨fun h => I.not_in_deletion f ((congrArg (· ∈ V) h).mp ha),m.stop.contains hv ha⟩
  · intro hs h
    rcases hs with he | ⟨Z,hz,hs,hm⟩
    · obtain ⟨b,hb,hbg⟩ := mem_image.mp (m.stop.covered g.2)
      have hbf : b ≠ f := fun heq => m.diff ((congrArg Prod.snd heq).symm.trans hbg)
      have hm : g.2 ∈ (T.erase f).image Prod.snd :=
        mem_image.mpr ⟨b,mem_erase.mpr ⟨hbf,hb⟩,hbg⟩
      exact (mem_erase.mp (h.forces m.stop (held_subset m.win) he hm)).1 rfl
    · exact (mem_erase.mp (hs (h.forces m.stop (held_subset m.win) hz hm))).1 rfl

theorem bonus_iff :
    (I.states.filter (bonus I f g)).Nonempty ↔ ¬ I.Vacant f.1 g.2 := by
  refine ⟨?_,fun h => m.bonus_exists (m.occupied_iff.mp h)⟩
  rintro ⟨X,hx⟩ h
  obtain ⟨_,⟨_,hm⟩,he⟩ := mem_filter.mp hx
  obtain ⟨b,hb,hbg⟩ := mem_image.mp hm
  have hbf : b ≠ f := fun heq => m.diff ((congrArg Prod.snd heq).symm.trans hbg)
  have ht : g.2 ∈ (X.erase f).image Prod.snd :=
    mem_image.mpr ⟨b,mem_erase.mpr ⟨hbf,hb⟩,hbg⟩
  exact (mem_erase.mp (h.forces m.stop (held_subset m.win) he ht)).1 rfl

theorem preserved (hn : ¬ I.Vacant f.1 g.2) :
    (I.insertOffer f g).Terminal (insert g T) ∧
    (I.insertOffer f g).held (insert g T) = I.held T := by
  have h := m.replay_survivor m.stop.reach (m.occupied_iff.mp hn)
  rw [resolve_lift _ _ m.both_stop.1 m.both_stop.2] at h
  have ht := h.terminal_of_covered fun t =>
    mem_image.mp (image_subset_image (subset_insert g T) (m.stop.covered t))
  refine ⟨ht,eq_of_subset_of_card_le ?_ (by rw [ht.held_card,m.stop.held_card])⟩
  intro a ha
  obtain ⟨ha,hbest⟩ := mem_held.mp ha
  rcases mem_insert.mp ha with he | ha
  · subst a
    obtain ⟨b,hb,hbg⟩ := mem_image.mp (m.stop.covered g.2)
    exact False.elim (hbest ⟨b,mem_insert_of_mem hb,m.beats_inserted hb hbg⟩)
  · refine mem_held.mpr ⟨ha,?_⟩
    rintro ⟨b,hb,hba⟩
    exact hbest ⟨b,mem_insert_of_mem hb,m.beats hb ha hba⟩

end StableMatching.Market.Move
