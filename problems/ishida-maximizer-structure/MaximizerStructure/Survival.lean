import MaximizerStructure.Decoding

/-!
For an arbitrary insertion, project the new states back to the old
market. The projection forgets whether f has been restored. A state
is represented exactly if deleting f leaves a reachable history, or
if the remaining offers contain a reachable history visiting the new
receiver.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y Z : History n}

/-- Condition on old histories only. -/
def survives (I : Market n) (f g : Event n) (X : History n) : Prop :=
  I.Reach (X.erase f) ∨ ∃ Z, I.Reach Z ∧ Z ⊆ X.erase f ∧ g.2 ∈ Z.image Prod.snd

/-- Condition giving a second history over the same projection. -/
def bonus (I : Market n) (f g : Event n) (X : History n) : Prop :=
  both f g X ∧ I.Reach (X.erase f)

variable (m : I.Move T f g)
include m

/-- A new run can use no offer outside the old terminal set, except g. -/
theorem subset (hx : (I.insertOffer f g).Reach X) : X ⊆ insert g T := by
  induction hx with
  | start => exact empty_subset _
  | @step X e hx hn hr ih =>
    refine insert_subset ?_ ih
    by_cases heg : e = g
    · exact mem_insert.mpr (.inl heg)
    refine mem_insert_of_mem ?_
    by_contra heT
    have hrow : e.1 ≠ f.1 := by
      intro he
      have hlt : I.ask f < I.ask e := by
        rcases lt_trichotomy (I.ask f) (I.ask e) with h | h | h
        · exact h
        · exact False.elim (heT (I.ask_inj he.symm h ▸ held_subset m.win))
        · exact False.elim (heT (m.stop.reach.previous (held_subset m.win) e ⟨he,h⟩).1)
      have hep : (I.insertOffer f g).Earlier f e := by
        refine ⟨he.symm,?_⟩
        simp only [insertOffer,if_neg m.ne,if_neg heg]
        omega
      obtain ⟨_,b,hb,hbf⟩ := hr f hep
      obtain ⟨hb',hb''⟩ := m.reverse_beats (held_subset m.win) (ih hb) hbf
      exact (mem_held.mp m.win).2 ⟨b,hb',hb''⟩
    apply heT
    apply m.stop.closed
    intro a ha
    have hag : a ≠ g := fun eq =>
      hrow (ha.1.symm.trans ((congrArg Prod.fst eq).trans m.same))
    have h' : (I.insertOffer f g).Earlier a e := by
      refine ⟨ha.1,?_⟩
      simp only [insertOffer,if_neg hag,if_neg heg]
      have := ha.2
      omega
    obtain ⟨ha',b,hb,hba⟩ := hr a h'
    have hT := (mem_insert.mp (ih ha')).resolve_left hag
    obtain ⟨hb',hb''⟩ := m.reverse_beats hT (ih hb) hba
    exact ⟨hT,b,hb',hb''⟩

/-- Until f is restored, the new run with just g deleted is an old run. -/
theorem reverse_tail (hx : (I.insertOffer f g).Reach X) (hn : f ∉ X) :
    I.Reach (X.erase g) := by
  induction hx with
  | start => rw [erase_empty]; exact .start
  | @step X e hx hf hr ih =>
    have hn' : f ∉ X := fun h => hn (mem_insert_of_mem h)
    have hne : e ≠ f := fun eq => hn (mem_insert.mpr (.inl eq.symm))
    by_cases heg : e = g
    · subst e
      simpa [hf] using ih hn'
    · have h := m.subset (.step hx hf hr) (mem_insert_self _ _)
      have ha := m.reverse_ready (m.subset hx) h hne hr
      rw [shadow,if_neg heg] at ha
      rw [erase_insert_of_ne heg]
      exact append_ready (ih hn') ha

theorem no_restore (hx : (I.insertOffer f g).Reach X) (hn : f ∉ X) :
    I.Reach ((X.image (shadow g f)).erase f) := by
  have he : (X.image (shadow g f)).erase f = X.erase g := by
    ext a
    constructor
    · intro ha
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha'
      by_cases hbg : b = g
      · simp [shadow,hbg] at hne
      · simp [shadow,hbg,hb]
    · intro ha
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      exact mem_erase.mpr ⟨fun h => hn (h ▸ ha'),mem_image.mpr ⟨a,ha',by simp [shadow,hne]⟩⟩
  rw [he]
  exact m.reverse_tail hx hn

theorem survives_projection (hx : (I.insertOffer f g).Reach X) :
    survives I f g (X.image (shadow g f)) := by
  by_cases hn : f ∈ X
  · obtain ⟨Y,hy,hsub,hf,hr⟩ := hx.before hn
    obtain ⟨_,b,hb,hbg⟩ := hr g (m.earlier_win.mpr (.inl rfl))
    have hne : b ≠ g := fun he => hbg.2.ne (congrArg (I.insertOffer f g).keep he.symm)
    refine .inr ⟨Y.erase g,m.reverse_tail hy hf,?_,
      mem_image.mpr ⟨b,mem_erase.mpr ⟨hne,hb⟩,hbg.1⟩⟩
    intro a ha
    obtain ⟨hag,ha'⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun h => hf (h ▸ ha'),mem_image.mpr ⟨a,hsub ha',by simp [shadow,hag]⟩⟩
  · exact .inl (m.no_restore hx hn)

end StableMatching.Market.Move
