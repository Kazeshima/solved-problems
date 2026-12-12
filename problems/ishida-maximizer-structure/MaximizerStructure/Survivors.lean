import MaximizerStructure.Survival

/-!
The two old-history conditions suffice. If the receiver can be
visited independently of f, replay that prefix first and keep it
throughout the remaining simulation.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y Z : History n}

theorem same_lower (g : Event n) (hn : f ∉ X) : lower f g X = X := by
  rw [lower]
  refine Eq.trans (image_congr (g := id) ?_) image_id
  intro x hx
  have h : x ≠ f := fun eq => hn (eq ▸ hx)
  simp [shadow,h]

theorem same_lift (g : Event n) (hn : f ∉ X) : lift f g X = X := by
  rw [lift,if_neg (fun h => hn h.1)]
  exact same_lower _ hn

theorem ready_erase (hx : I.Reach X) (hf : f ∈ X) : I.Ready (X.erase f) f := by
  intro a ha
  obtain ⟨ha',b,hb,hba⟩ := hx.previous hf a ha
  have hn : a ≠ f := fun eq => ha.2.ne (congrArg I.ask eq)
  have hn' : b ≠ f := fun eq =>
    hn (Prod.ext ha.1 (hba.1.symm.trans (congrArg Prod.snd eq)))
  exact ⟨mem_erase.mpr ⟨hn,ha'⟩,b,mem_erase.mpr ⟨hn',hb⟩,hba⟩

variable (m : I.Move T f g)
include m

theorem replay_without (hx : I.Reach X) (hn : f ∉ X) :
    (I.insertOffer f g).Reach X := by
  induction hx with
  | start => exact .start
  | @step X e hx hne hr ih =>
    have hneq : e ≠ f := fun eq => hn (mem_insert.mpr (.inl eq.symm))
    have he := m.stop.contains (.step hx hne hr) (mem_insert_self _ _)
    have h := m.ready he hr (m.stop.contains hx) Subset.rfl
    rw [shadow,if_neg hneq] at h
    exact .step (ih (fun h => hn (mem_insert_of_mem h))) hne h

theorem replay_lower (hx : I.Reach X) (he : I.Reach (X.erase f)) :
    (I.insertOffer f g).Reach (lower f g X) := by
  by_cases hn : f ∈ X
  · have hr := m.ready (held_subset m.win) (ready_erase hx hn) (m.stop.contains he) Subset.rfl
    have hu := append_ready (m.replay_without he (by simp)) hr
    have h := same_lower g (show f ∉ X.erase f by simp)
    have heq : lower f g X = insert (shadow f g f) (X.erase f) := by
      conv => lhs; rw [← insert_erase hn]
      rw [lower,image_insert]
      exact congrArg (insert (shadow f g f)) h
    rwa [heq]
  · rw [same_lower g hn]
    exact m.replay_without hx hn

theorem replay_union (hx : I.Reach X) (hz : I.Reach Z) (hn : f ∉ Z)
    (ht : g.2 ∈ Z.image Prod.snd) : (I.insertOffer f g).Reach (lift f g (X ∪ Z)) := by
  induction hx with
  | start =>
    rw [empty_union,same_lift g hn]
    exact m.replay_without hz hn
  | @step X e hx hne hr ih =>
    have he := m.stop.contains (.step hx hne hr) (mem_insert_self _ _)
    have htop : g.2 ∈ (X ∪ Z).image Prod.snd := image_subset_image subset_union_right ht
    have hp := m.ready he hr (m.stop.contains hx) (subset_union_left.trans (full_lift f htop))
    have ha := append_ready ih hp
    rw [insert_union,lift_insert]
    split
    · rename_i hb
      have hy : I.Reach (insert e (X ∪ Z)) := by
        rw [← insert_union]
        exact (Reach.step hx hne hr).union hz
      exact append_ready ha (m.restore hy hb (by
        rw [lower,image_insert]
        exact insert_subset_insert _ (lower_lift _ _ _)))
    · exact ha

theorem replay_survivor (hx : I.Reach X) (hs : survives I f g X) :
    (I.insertOffer f g).Reach (lift f g X) := by
  rcases hs with he | ⟨Z,hz,hsub,ht⟩
  · have hr := m.replay_lower hx he
    rw [lift]
    split
    · rename_i hb
      exact append_ready hr (m.restore hx hb Subset.rfl)
    · exact hr
  · have hn : f ∉ Z := fun h => (mem_erase.mp (hsub h)).1 rfl
    have h := m.replay_union hx hz hn ht
    rwa [union_eq_left.mpr (hsub.trans (erase_subset _ _))] at h

end StableMatching.Market.Move
