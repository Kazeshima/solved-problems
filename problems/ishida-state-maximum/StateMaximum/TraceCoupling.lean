import StateMaximum.Machine
import StateMaximum.Overflow

/-!
Connect the observed deferred-acceptance run to the abstract allocation
process driven by its answers. When all receivers have been touched
by time T and no current rank above h-b has occurred, completion is
guaranteed. The ordinary loads at any earlier incomplete time are the
loads in a subhistory.
-/

open Finset StableMatching StableMatching.Market StateMaximum.Allocation
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock.Plan
variable {n h b T : ℕ} (A : Plan n h b T) (x : Cases n h T) {t : ℕ}

theorem log_touched (t : ℕ) {r : Fin h} (hr : site A.hn r ∈ (A.log x t).image Prod.snd) :
    r ∉ unseen (A.draw x) t := by
  intro hu
  have hn : ∀ s < t, A.draw x s ≠ r := by simpa [unseen] using hu
  clear hu
  induction t with
  | zero =>
    change site A.hn r ∈ (∅ : History n).image Prod.snd at hr
    simp at hr
  | succ t ih =>
    by_cases he : Enabled h b (A.step x t)
    · rw [A.log_next x he,image_insert] at hr
      rcases mem_insert.mp hr with hm | hm
      · exact hn t (Nat.lt_succ_self _) (site_inj A.hn hm.symm)
      · exact ih hm (fun s hs => hn s (by omega))
    · unfold log at hr
      rw [A.next,if_neg he] at hr
      exact ih hr (fun s hs => hn s (by omega))

theorem not_filled (ht : 0 < missing (A.draw x) t) :
    ¬ (base x).Filled b A.team (block A.hn) (A.log x t) := by
  intro hx
  obtain ⟨r,hr⟩ := card_pos.mp ht
  exact A.log_touched x t (by rw [hx.touched]; exact mem_image_of_mem _ (mem_univ r)) hr

def Synced (t : ℕ) : Prop :=
  (base x).Running b A.team (block A.hn) (A.log x t) (A.row x t) ∧
  pointers (A.log x t) (A.row x t) + 1 = current (A.draw x) t ∧
  (∀ r, (base x).load b (A.log x t) (site A.hn r) = ordinary (A.draw x) t r) ∧
  (∀ s < t, site A.hn (A.draw x s) ∈ (A.log x t).image Prod.snd)

theorem synced_start : A.Synced x 0 := by
  refine ⟨(base x).running_start _ _ A.member,?_,?_,?_⟩
  · rfl
  · intro r
    change (base x).load b ∅ (site A.hn r) = 0
    exact (base x).load_empty _ (by simp)
  · intro s hs
    omega

theorem running_short (hr : (base x).Running b A.team (block A.hn) (A.log x t) (A.row x t)) :
    ((A.log x t).image Prod.snd).card < h := by
  have hs : insert (A.row x t) (((base x).race b).holders (A.log x t)) ⊆ A.team :=
    insert_subset hr.current ((image_subset_image held_subset).trans hr.rows)
  have hc := card_le_card hs
  rw [card_insert_of_not_mem hr.free,hr.reach.holders_card,A.size] at hc
  exact hc

theorem synced_next (hs : A.Synced x t) (hc : current (A.draw x) t ≤ h-b) :
    (base x).Filled b A.team (block A.hn) (A.log x (t+1)) ∨ A.Synced x (t+1) := by
  obtain ⟨hr,hp,hl,hu⟩ := hs
  have he : Enabled h b (A.step x t) := ⟨A.running_short x hr,by
    change b + pointers (A.log x t) (A.row x t) < h
    omega⟩
  obtain ⟨_,hf | ⟨hx,hq⟩⟩ := A.progress x he (A.valid x t)
  · exact .inl hf
  right
  refine ⟨hx,?_,?_,?_⟩
  · rw [hq,hp,hl,current_next,small]
  · have hb := he.2.trans_le A.hn
    have hg : (base x).grade b (A.row x t,site A.hn (A.draw x t)) = current (A.draw x) t := by
      rw [A.sampled_target x he]
      exact (hr.reach.next_designated hr.free hb).2.2.trans hp
    intro r
    rw [A.log_next x he,load_insert,hg,ordinary_next]
    by_cases hy : r = A.draw x t
    · subst r
      rw [Function.update_self,Function.update_self,hl]
    · have hne : site A.hn r ≠ site A.hn (A.draw x t) := fun h => hy (site_inj _ h)
      rw [Function.update_of_ne hne,Function.update_of_ne hy,hl]
  · intro s hst
    rw [A.log_next x he,image_insert]
    rcases (Nat.le_of_lt_succ hst).lt_or_eq with hs | rfl
    · exact mem_insert_of_mem (hu s hs)
    · exact mem_insert_self _ _

theorem coupled (ht : t ≤ T) (hc : offers (A.draw x) (h-b+1) T = 0) :
    (base x).Filled b A.team (block A.hn) (A.log x t) ∨ A.Synced x t := by
  induction t with
  | zero => exact .inr (A.synced_start x)
  | succ t ih =>
    rcases ih (by omega) with hf | hs
    · have hn : ¬ Enabled h b (A.step x t) := by
        intro he
        have hh := he.1
        change ((A.log x t).image Prod.snd).card < h at hh
        rw [hf.touched,block_card] at hh
        omega
      left
      unfold log
      rw [A.next,if_neg hn]
      exact hf
    apply A.synced_next x hs
    by_contra hn
    have hu := single_le_sum (f := fun s =>
      if h-b+1 ≤ current (A.draw x) s then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show t < T from ht))
    have hh : h-b+1 ≤ current (A.draw x) t := lt_of_not_ge hn
    have hm : 1 ≤ offers (A.draw x) (h-b+1) T := by
      simpa only [if_pos hh,offers] using hu
    omega

theorem completion (ht : missing (A.draw x) T = 0)
    (hc : offers (A.draw x) (h-b+1) T = 0) :
    (base x).Filled b A.team (block A.hn) (A.log x T) := by
  rcases A.coupled x le_rfl hc with hf | ⟨hr,_,_,hu⟩
  · exact hf
  have hs : block A.hn ⊆ (A.log x T).image Prod.snd := by
    intro s hs
    obtain ⟨r,_,rfl⟩ := mem_image.mp hs
    by_contra hn
    have he : r ∈ unseen (A.draw x) T := by
      have hh : ∀ s < T, A.draw x s ≠ r := fun s h hsr => hn (hsr ▸ hu s h)
      simpa [unseen] using hh
    exact (not_lt_of_ge ht.le) (card_pos.mpr ⟨_,he⟩)
  have hi := card_le_card hs
  rw [block_card] at hi
  exact False.elim ((not_lt_of_ge hi) (A.running_short x hr))

end StateMaximum.RandomBlock.Plan
