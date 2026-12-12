import Shared.Exchange
import Shared.EndRuns

/-!
The first right exchange erases the first two opportunities to
begin an improvement, except for the start of the merged run.
A surviving improvement therefore starts at that run.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem walk_lead (a : Bool) (u : List α) (m : Mask α) (b : Bool) :
    walk a (ink a u++m) b = walk a m b := by
  by_cases e : u = []
  · simp [e]
  · simp [walk_prefix e]

theorem tl_lead (a : Bool) (u : List α) : tl a (ink a u) = a := by
  by_cases e : u = []
  · simp [e]
  · exact tl_ink e _ _

theorem first_swap (h : 1 < starts false m) :
    ∃ (g d v : List α) (z : Mask α),
      m = ink false g++ink true d++ink false v++z ∧
      d ≠ [] ∧ v ≠ [] ∧ hd z false = true := by
  have hw : 2 < walk false m false := by rw [walk_cost]; omega
  obtain ⟨g,t,rfl,ht⟩ := first_run false m
  rw [walk_lead] at hw
  have hn : t ≠ [] := by intro e; simp [e] at hw
  obtain ⟨d,r,rfl,hd,hr⟩ := maximal_run ht hn
  rw [walk_prefix hd] at hw
  have hn : r ≠ [] := by intro e; simp [e,ch] at hw
  obtain ⟨v,z,rfl,hv,hz⟩ := maximal_run hr hn
  rw [walk_prefix hv] at hw
  have hn : z ≠ [] := by intro e; simp [e,ch] at hw
  exact ⟨g,d,v,z,by simp,hd,hv,(hd_def hn _ _).trans hz⟩

theorem merged_save {d : List α} {z : Mask α}
    (ho : Best (l++z))
    (hd : d ≠ []) (hz : Shared.hd z false = true)
    (hs : Saving false false (ink true d++z)) :
    FrontSave false false (ink true d++z) := by
  have hn : z ≠ [] := by intro he; simp [he] at hz
  obtain ⟨w,r,rfl,hw,_⟩ := maximal_run hz hn
  have hh : Best ((l++ink true w)++r) := by
    simpa using ho
  have hk : Optimal true false r := by simpa [tl_ink hw] using hh.post
  have hs' : Saving false false (ink false []++(ink true (d++w)++r)) := by
    simpa using hs
  simpa using hs'.first (by simp [hd]) hk

theorem first_tile {d : List α} {z : Mask α} (hd : d ≠ []) (hz : Shared.hd z false = true)
    (hs : FrontSave false false (ink true d++z)) :
    ∃ k s r, z = k++s++r ∧ Tile (ink true d++k) ∧ OptionalAct s ∧
      Shared.hd k false = true ∧ tl true k = false ∧ tl false s ≠ Shared.hd r false := by
  obtain ⟨p,r,q,he,hp,_,hr⟩ := hs
  obtain ⟨t,s,rfl,ht,hs⟩ := hp.tile
  have hh : Shared.hd t false = true := by
    have := congrArg (fun m => Shared.hd m false) he
    simp only [hd_append,hd_ink hd] at this
    exact (hd_def ht.ne _ _).trans this.symm
  have htl : tl true t = false := by rw [ht.last false,hh]; rfl
  rw [List.append_assoc] at he
  obtain ⟨k,rfl,rfl,hk⟩ := chop he (by simp [htl])
  have hk' : Shared.hd k false = true := (hd_def hk _ _).trans (by simpa only [hd_append] using hz)
  simp only [tl_append, tl_ink hd] at htl hr
  rw [htl] at hr
  exact ⟨k,s,r,by simp,ht,hs,hk',htl,hr⟩

theorem no_pair {d : List α} {k s : Mask α}
    (ho : Best (l++(k++s)++r)) (hl : tl false l = false)
    (hp : Pair (ink true d++k)) (hs : OptionalAct s)
    (hh : hd k false = true) (ht : tl true k = false) (hr : tl false s ≠ hd r false) :
    False := by
  have he : k ≠ [] := by intro e; simp [e] at hh
  obtain ⟨n,hn⟩ := (hp.shrink hh).act
  obtain ⟨q,hq⟩ := hs.prepend hn
  refine ho.localize.noAct hq ?_ ?_
  · rw [hl,hd_append,hd_def he _ false,hh]
    simp
  · rw [tl_append,tl_def he _ true,ht]
    exact hr

end Hughes.Gap.Shared
