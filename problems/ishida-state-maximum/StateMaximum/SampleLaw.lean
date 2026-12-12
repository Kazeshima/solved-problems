import StateMaximum.Machine
import StateMaximum.OutsideProbe

/-!
Earlier answers from a proposer key are exactly offers from that
row. The next answer is fresh and fewer than l sites have been
excluded. A fallback key is used only once before the horizon.
-/

open Finset StableMatching StableMatching.Market StateMaximum.Allocation
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock.Plan
variable {n h b T : ℕ} (A : Plan n h b T) (x : Cases n h T) {t : ℕ}

theorem posted {p : Agent n} {r : Fin h}
    (hr : r ∈ A.machine.used x t (.inl p)) : (p,site A.hn r) ∈ A.log x t := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  obtain ⟨hst,hp⟩ := mem_filter.mp hs
  by_cases he : Enabled h b (A.step x s)
  · rw [A.active_query x he] at hp
    have hm : A.row x s = p := Sum.inl.inj hp
    subst p
    apply A.log_mono x (mem_range.mp hst : s+1 ≤ t)
    rw [A.log_next x he]
    exact mem_insert_self _ _
  · rw [A.extra_key x he] at hp
    contradiction

theorem used_le (p : Agent n) (t : ℕ) :
    (A.machine.used x t (.inl p)).card ≤ pointers (A.log x t) p := by
  apply card_le_card_of_injOn (fun r => (p,site A.hn r))
  · intro r hr
    exact mem_filter.mpr ⟨A.posted x hr,rfl⟩
  · intro r _ s _ he
    exact site_inj A.hn (congrArg Prod.snd he)

theorem no_extra (he : ¬ Enabled h b (A.step x t)) (ht : t < T) :
    A.machine.used x t (A.machine.query x t).1 = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨r,hr⟩
  obtain ⟨s,hs,_⟩ := mem_image.mp hr
  obtain ⟨hs,hq⟩ := mem_filter.mp hs
  rw [A.extra_key x he] at hq
  by_cases hen : Enabled h b (A.step x s)
  · rw [A.active_query x hen] at hq
    contradiction
  · rw [A.extra_key x hen] at hq
    have hu := congrArg Fin.val (Sum.inr.inj hq)
    change min s T = min t T at hu
    have hst := mem_range.mp hs
    omega

theorem fresh (ht : t < T) : A.draw x t ∉ A.machine.used x t (A.machine.query x t).1 := by
  by_cases he : Enabled h b (A.step x t)
  · have hx := A.runs x (A.valid x t) he
    have hb : b + pointers (A.log x t) (A.row x t) < n := he.2.trans_le A.hn
    have hn := (hx.reach.next_designated hx.free hb).1
    rw [A.active_query x he]
    intro hr
    have hu := A.posted x hr
    rw [A.sampled_target x he] at hu
    exact hn hu
  · rw [A.no_extra x he ht]
    simp

theorem exclusions (ht : t < T) :
    (A.machine.used x t (A.machine.query x t).1).card ≤ h - b := by
  by_cases he : Enabled h b (A.step x t)
  · rw [A.active_query x he]
    refine le_trans (A.used_le x (A.row x t) t) ?_
    have := he.2
    unfold log row
    omega
  · rw [A.no_extra x he ht]
    simp

theorem law (hb : b ≤ h) (ht : t < T) :
    Upper univ A.draw b t ∧ Lower univ A.draw h t := by
  have he := A.machine.law (fun x => A.fresh x ht) (fun x => A.exclusions x ht)
  rw [Fintype.card_fin,Nat.sub_sub_self hb] at he
  exact he

theorem outsider_unused {p : Agent n} (hp : p ∉ A.team) (t : ℕ) :
    A.machine.used x t (.inl p) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨r,hr⟩
  have hu := A.posted x hr
  have hs : (A.log x t).image Prod.fst ⊆ A.team := by
    rcases (A.valid x t).2 with hc | hc <;> exact hc.rows
  exact hp (hs (mem_image_of_mem _ hu))

theorem outside_law {p : Agent n} (hp : p ∉ A.team) (i : Fin h) (t : ℕ) :
    Upper univ (probe A.draw t (fun x => rows x p i)) h t := by
  have hm := A.machine.outsider (.inl p) i t (fun x => A.outsider_unused x hp t)
  rw [Fintype.card_fin] at hm
  exact hm

end StateMaximum.RandomBlock.Plan
