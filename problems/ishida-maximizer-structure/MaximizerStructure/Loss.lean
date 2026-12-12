import MaximizerStructure.Gain

/-!
The local obstruction is equivalent to losing an old state.
A witnessing transition produces a lost state immediately after
the transition, even if it is the first offer to its receiver.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {T X Y : History n} {f g : Event n}

variable (m : I.Move T f g)
include m

theorem obstruction_loss (h : I.EssentialBefore f g.2) :
    ∃ Y, I.Reach Y ∧ ¬ survives I f g Y := by
  obtain ⟨X,x,a,hx,ht,hn,hr,hf,_,ha,_,hb⟩ := h.witness m.stop m.win
  have hno : ∀ Z, I.Reach Z → Z ⊆ (insert x X).erase f → x ∉ Z := by
    intro Z hz hs hm
    obtain ⟨_,b,hb',hba⟩ := hz.previous hm a ha
    obtain ⟨hbf,hb'⟩ := mem_erase.mp (hs hb')
    have hne : b ≠ x := by
      intro heq
      have hh := Prod.ext (ha.1.trans (congrArg Prod.fst heq.symm)) hba.1.symm
      exact ha.2.ne (congrArg I.ask (hh.trans heq))
    exact hb ⟨b,mem_erase.mpr ⟨hbf,(mem_insert.mp hb').resolve_left hne⟩,hba⟩
  refine ⟨insert x X,.step hx hn hr,?_⟩
  rintro (he | ⟨Z,hz,hs,hm⟩)
  · have hne : x ≠ f := by
      intro heq
      exact hn (heq.symm ▸ hf)
    exact hno _ he Subset.rfl (mem_erase.mpr ⟨hne,mem_insert_self _ _⟩)
  · obtain ⟨b,hb',hbt⟩ := mem_image.mp hm
    have hne : b ≠ x := fun heq => hno _ hz hs (heq ▸ hb')
    have hm := (mem_insert.mp (mem_erase.mp (hs hb')).2).resolve_left hne
    exact ht (mem_image.mpr ⟨b,hm,hbt⟩)

theorem loss_iff : (∃ X, I.Reach X ∧ ¬ survives I f g X) ↔ I.EssentialBefore f g.2 := by
  refine ⟨?_,m.obstruction_loss⟩
  rintro ⟨X,hx,hn⟩
  refine by_contra fun hs => hn ?_
  have h := m.survives_projection (m.lifted hs hx)
  rwa [decode_lift f (m.unused hx)] at h

end StableMatching.Market.Move
