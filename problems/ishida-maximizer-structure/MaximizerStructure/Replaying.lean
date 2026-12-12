import MaximizerStructure.Lift

/-!
Run the old schedule in the new market. A shadow offer is enough until
f and the new receiver have both appeared. At that point also put back f.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

theorem append_ready {I : Market n} (hx : I.Reach X) (hr : I.Ready X e) :
    I.Reach (insert e X) := by
  by_cases hn : e ∈ X
  · rwa [insert_eq_of_mem hn]
  · exact .step hx hn hr

variable (m : I.Move T f g)
include m

/-- Transferring all the necessary predecessors and rejection witnesses
suffices for readiness of a shadow event. -/
theorem ready (he : e ∈ T) (hr : I.Ready X e) (hT : X ⊆ T) (hY : X ⊆ Y) :
    (I.insertOffer f g).Ready Y (shadow f g e) := by
  intro a ha
  obtain ⟨ha,b,hb,hba⟩ := hr a ((m.earlier_shadow he).mp ha)
  exact ⟨hY ha,b,hY hb,m.beats (hT hb) (hT ha) hba⟩

/-- After g's receiver has another bidder it will reject g.
The old final offer f can then be made. -/
theorem restore (hx : I.Reach X) (hb : both f g X) (hy : lower f g X ⊆ Y) :
    (I.insertOffer f g).Ready Y f := by
  have ht := m.stop.contains hx
  intro a ha
  rcases m.earlier_win.mp ha with heq | ha
  · subst a
    obtain ⟨b,hb',hbg⟩ := mem_image.mp hb.2
    have hne : b ≠ f := fun eq => m.diff (eq ▸ hbg)
    exact ⟨hy (mem_image.mpr ⟨f,hb.1,by simp [shadow]⟩),
      b,hy (mem_lower g hb' hne),m.beats_inserted (ht hb') hbg⟩
  · obtain ⟨ha',b,hb',hba⟩ := hx.previous hb.1 a ha
    have hne : a ≠ f := fun eq => ha.2.ne (congrArg I.ask eq)
    have hne' : b ≠ f := by
      intro heq
      apply hne
      exact Prod.ext ha.1 (hba.1.symm.trans (congrArg Prod.snd heq))
    exact ⟨hy (mem_lower g ha' hne),b,hy (mem_lower g hb' hne'),
      m.beats (ht hb') (ht ha') hba⟩

variable (safe : ¬ I.EssentialBefore f g.2)
include safe

theorem next (hx : I.Reach X) (hn : e ∉ X) (hr : I.Ready X e) :
    (I.insertOffer f g).Ready (lift f g X) (shadow f g e) := by
  have ht := m.stop.contains hx
  have he := m.stop.contains (.step hx hn hr) (mem_insert_self _ _)
  by_cases hu : g.2 ∈ X.image Prod.snd
  · exact m.ready he hr ht (full_lift f hu)
  · have her : I.Ready (X.erase f) e :=
      by_contra (fun bad => safe ⟨X,e,hx,hu,hn,hr,bad⟩)
    exact m.ready he her ((erase_subset _ _).trans ht)
      ((erased f g X).trans (lower_lift _ _ _))

theorem lifted (hx : I.Reach X) : (I.insertOffer f g).Reach (lift f g X) := by
  induction hx with
  | start =>
    simp [lift,both,lower]
    exact .start
  | @step X e hx hn hr ih =>
    have h := append_ready ih (m.next safe hx hn hr)
    rw [lift_insert]
    split
    · rename_i hb
      exact append_ready h (m.restore (.step hx hn hr) hb (by
        rw [lower,image_insert]
        exact insert_subset_insert _ (lower_lift _ _ _)))
    · exact h

theorem extra (hx : I.Reach X) (hb : both f g X) :
    ∃ Y, I.Reach Y ∧ both f g Y ∧ (I.insertOffer f g).Reach (lower f g Y) := by
  induction hx with
  | start => simp [both] at hb
  | @step X e hx hn hr ih =>
    by_cases h : both f g X
    · exact ih h
    · refine ⟨_,.step hx hn hr,hb,?_⟩
      have h' := append_ready (m.lifted safe hx) (m.next safe hx hn hr)
      rw [lift,if_neg h] at h'
      rw [lower,image_insert]
      exact h'

end StableMatching.Market.Move
