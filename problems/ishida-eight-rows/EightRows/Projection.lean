import StateMaximum.Deficit

/-!
Projecting on any collection of receivers gives a valid history after
moving those receivers to the front of each proposer's list. Receiver
priorities are unchanged. The final owner of a visited outside colour
is neither a returning row nor a holder in the projected history.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {W : Finset (Agent n)} {X Y : History n}
  {e : Event n} {p c : Agent n}

/-- Delete every offer outside W. The surviving offers are legal
with W first even when offers to W had been interspersed with others. -/
theorem Reach.project (hx : I.Reach X) (W : Finset (Agent n)) :
    (I.front W).PrefixRun (fun _ => W.card) (inside W X) := by
  have hr : (I.front W).Reach (inside W X) := by
    induction hx with
    | start => simp only [inside,filter_empty]; exact .start
    | @step X e _ hn hr ih =>
      unfold inside at *
      rw [filter_insert]
      split
      · rename_i he
        apply Reach.step ih (fun h => hn (mem_filter.mp h).1)
        intro f hf
        obtain ⟨hw,hf⟩ :=
          (I.defer_earlier Wᶜ (by simpa using he : e.2 ∉ Wᶜ)).mp hf
        have hfw : f.2 ∈ W := by simpa using hw
        obtain ⟨hfx,g,hg,hgf⟩ := hr f hf
        exact ⟨mem_filter.mpr ⟨hfx,hfw⟩,g,mem_filter.mpr ⟨hg,hgf.1.symm ▸ hfw⟩,hgf⟩
      · exact ih
  apply ((I.front_initial W).prefix_iff hr).mpr
  intro r hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hr
  exact (mem_filter.mp he).2

theorem projected_held :
    e ∈ (I.front W).held (inside W X) ↔ e ∈ I.held X ∧ e.2 ∈ W := by
  rw [mem_held,mem_held]
  constructor
  · rintro ⟨he,h⟩
    obtain ⟨he,hw⟩ := mem_filter.mp he
    refine ⟨⟨he,?_⟩,hw⟩
    rintro ⟨g,hg,hge⟩
    exact h ⟨g,mem_filter.mpr ⟨hg,hge.1.symm ▸ hw⟩,hge⟩
  · rintro ⟨⟨he,h⟩,hw⟩
    refine ⟨mem_filter.mpr ⟨he,hw⟩,?_⟩
    rintro ⟨g,hg,hge⟩
    exact h ⟨g,(mem_filter.mp hg).1,hge⟩

theorem Reach.outside_holder (hx : I.Reach X) (he : e ∈ I.held X)
    (hw : e.2 ∉ W) : e.1 ∉ (I.front W).holders (inside W X) := by
  intro h
  obtain ⟨f,hf,hfe⟩ := mem_image.mp h
  obtain ⟨hf,hwf⟩ := projected_held.mp hf
  exact hw ((hx.held_row hf he hfe) ▸ hwf)

def returnsAfter (I : Market n) (X : History n) (c p : Agent n) :=
  ∃ e ∈ X, I.Earlier (p,c) e

/-- A nonempty set of rows returning after a colour requires some
other bidder to hold it. This bidder cannot hold a projected slot. -/
theorem Reach.outside_winner (hx : I.Reach X) (hw : c ∉ W)
    (hp : I.returnsAfter X c p) :
    ∃ r, (r,c) ∈ X ∧ ¬ I.returnsAfter X c r ∧
        r ∉ (I.front W).holders (inside W X) := by
  obtain ⟨e,he,hec⟩ := hp
  obtain ⟨⟨r,s⟩,hg,hgc⟩ := I.best_at (hx.previous he _ hec).1
  change s = c at hgc
  subst s
  refine ⟨r,held_subset hg,?_,hx.outside_holder hg hw⟩
  rintro ⟨f,hf,hfc⟩
  exact (mem_held.mp hg).2 (hx.previous hf _ hfc).2

/-- A projected history and the subset of rows that visit a single
possible outside colour determine the original history. -/
theorem recover_projection
    (hx : ∀ e ∈ X, e.2 ∉ W → e.2 = c) (hy : ∀ e ∈ Y, e.2 ∉ W → e.2 = c)
    (hi : inside W X = inside W Y)
    (hc : ∀ r, (r,c) ∈ X ↔ (r,c) ∈ Y) : X = Y := by
  ext e
  by_cases hw : e.2 ∈ W
  · simpa [inside,hw] using (show e ∈ inside W X ↔ e ∈ inside W Y by rw [hi])
  · constructor
    · intro he
      have h := hx e he hw
      have he' : (e.1,c) ∈ X := by rwa [← h,Prod.mk.eta]
      simpa [← h] using (hc _).mp he'
    · intro he
      have h := hy e he hw
      have he' : (e.1,c) ∈ Y := by rwa [← h,Prod.mk.eta]
      simpa [← h] using (hc _).mpr he'

end StableMatching.Market
