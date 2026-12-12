import Shared.ArcSwap

/-!
From every minimum mask of cost greater than one there is an
exact exchange in each direction.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

/-- A failed exchange yields a strictly later candidate. -/
theorem advance {d : List α} {z : Mask α}
    (ho : Best (l++z)) (hc : Neat (l++z))
    (hl : tl false l = false) (hz : hd z false = true)
    (hu : ins l = u++d) (hd' : d ≠ []) (hs : Saving false false (ink true d++z)) :
    ∃ n, ShiftRight (l++z) n ∧ Best n := by
  generalize heq : z.length = j
  induction j using Nat.strongRecOn generalizing l z u d with
  | ind j ih =>
    obtain ⟨k,s,r,rfl,ht,hs',hh,hk,hr⟩ := first_tile hd' hz (merged_save ho hd' hz hs)
    rcases ht with hp|ht
    · exact (no_pair (l:=l) (by simpa using ho) hl hp hs' hh hk hr).elim
    obtain ⟨f,t,he,ht'⟩ := hs'.next hr
    have hh' : l++(k++s++r) = l++k++(ink false f++t) := by
      rw [← he]
      simp
    rw [hh'] at ho hc ⊢
    obtain ⟨p,e,d₁,hk',he',hd₁,k₁,k₂⟩ := terminal_swap ho hc hl ht' hu hd' ht hh hk
    rcases k₂ with hb|⟨_,hs''⟩
    · exact ⟨_,k₁,hb⟩
    let l' := l++p++ink true e++ink false (d₁++e++f)
    have htlt : t.length < j := by
      rw [List.append_assoc,he,hk'] at heq
      have := List.length_pos_iff.mpr he'
      simp only [List.length_append,ink_len] at heq
      omega
    have hj : l++k++(ink false f++t) = l'++t := by simp [l',hk']
    have hne : d₁++e++f ≠ [] := by simp [hd₁]
    have hl' : tl false l' = false := by
      unfold l'
      rw [tl_append,tl_ink hne]
    have hu' : ins l' = ins (l++p)++e := by simp [l',ins]
    rw [hj] at ho hc ⊢
    exact ih t.length htlt ho hc hl' ht' hu' he' hs'' rfl

theorem right_descent (ho : Best m) (hc : Neat m) (hn : 1 < starts false m) :
    ∃ n, ShiftRight m n ∧ Best n := by
  obtain ⟨g,d,v,z,rfl,hd',hv,hz⟩ := first_swap hn
  let l := ink false g++ink true d++ink false v
  let n := ink false (g++v)++(ink true d++z)
  have sw : ShiftRight (l++z) n :=
    ⟨ink false g,z,d,v,by simp [l],by simp [n],hd',hv,tl_lead _ _,hz⟩
  by_cases hb : Best n
  · exact ⟨n,sw,hb⟩
  have hs : Saving false false (ink true d++z) :=
    Saving.skip (u:=g++v) (saving_of_nonoptimal hb (sw.neat hc))
  have hl : tl false l = false := by simp [l,tl_ink hv]
  exact advance ho hc hl hz (u:=[]) (by simp [l,ins]) hd' hs

theorem starts_rev (m : Mask α) : starts false m.reverse = starts false m := by
  have hw := walk_rev false false m
  rw [walk_cost,walk_cost] at hw
  omega

theorem left_descent (ho : Best m) (hc : Neat m) (hn : 1 < starts false m) :
    ∃ n, ShiftLeft m n ∧ Best n := by
  obtain ⟨n,hs,hb⟩ := right_descent ho.rev hc.rev (by simpa [starts_rev] using hn)
  exact ⟨n.reverse,by simpa [ShiftLeft] using hs,hb.rev⟩

theorem left_cost (h : ShiftLeft m n) : starts false m = starts false n + 1 := by
  simpa [starts_rev] using Swap.starts h

end Hughes.Gap.Shared
