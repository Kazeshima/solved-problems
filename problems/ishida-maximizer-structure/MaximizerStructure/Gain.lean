import MaximizerStructure.Exact

/-!
Extremality forces some loss on every insertion. With a sole terminal
bidder every erasure is possible and the exact formula has no loss.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y Z : History n}

theorem Sole.erase_reach (hs : Sole T f) (ht : I.Terminal T) (hx : I.Reach X) :
    I.Reach (X.erase f) := by
  induction hx with
  | start => rw [erase_empty]; exact .start
  | @step X e hx hn hr ih =>
    by_cases h : e = f
    · subst e
      rw [erase_insert hn]
      exact hx
    · rw [erase_insert_of_ne h]
      exact Move.append_ready ih (hs.truncate ht hx hr)

namespace Move

variable (m : I.Move T f g)
include m

/-- If the terminal state survives, there is at least one bonus. -/
theorem bonus_exists (hs : survives I f g T) :
    (I.states.filter (bonus I f g)).Nonempty := by
  rcases hs with h | ⟨Z,hz,hsub,ht⟩
  · exact ⟨T,mem_filter.mpr ⟨mem_states.mpr m.stop.reach,m.both_stop,h⟩⟩
  obtain ⟨Y,hy,_,hn,hr⟩ := m.stop.reach.before (held_subset m.win)
  have he : f ∉ Y ∪ Z := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hn h
    · exact (mem_erase.mp (hsub h)).1 rfl
  have hre := hy.union hz
  have ha := append_ready hre (hr.mono subset_union_left)
  refine ⟨insert f (Y ∪ Z),mem_filter.mpr ⟨mem_states.mpr ha,⟨mem_insert_self _ _,?_⟩,?_⟩⟩
  · exact image_subset_image (subset_union_right.trans (subset_insert _ _)) ht
  · rwa [erase_insert he]

/-- Every locally optimal insertion loses at least one old state.
This includes the case where the number of bonuses is zero. -/
theorem loss_exists (best : (I.insertOffer f g).states.card ≤ I.states.card) :
    ∃ X, I.Reach X ∧ ¬ survives I f g X := by
  by_cases hn : survives I f g T
  · have hpos := (card_pos.mpr (m.bonus_exists hn)).trans_le (m.lost_ge_bonus best)
    obtain ⟨X,hx⟩ := card_pos.mp hpos
    exact ⟨X,mem_states.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · exact ⟨T,m.stop.reach,hn⟩

theorem sole_exact (hs : Sole T f) :
    (I.insertOffer f g).states.card =
      I.states.card + (I.states.filter (both f g)).card := by
  rw [m.exact_count]
  have h1 : (I.states.filter (survives I f g)) = I.states := by
    apply filter_true_of_mem
    exact fun X hx => .inl (hs.erase_reach m.stop (mem_states.mp hx))
  have h2 : (I.states.filter (bonus I f g)) = I.states.filter (both f g) := by
    apply filter_congr
    intro X hx
    exact and_iff_left (hs.erase_reach m.stop (mem_states.mp hx))
  rw [h1,h2]

end Move
end StableMatching.Market
