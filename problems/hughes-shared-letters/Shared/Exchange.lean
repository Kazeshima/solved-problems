import Shared.Best
import Shared.Transport

/-!
A right exchange moves an entire inserted run across the next
entire base run into a following inserted run. Reversing the
words gives the corresponding left exchange.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Swap (a b : Bool) (m n : Mask α) :=
  ∃ l r u v, m = l++(ink true u++ink false v)++r ∧
    n = l++(ink false v++ink true u)++r ∧
    u ≠ [] ∧ v ≠ [] ∧ tl a l = false ∧ hd r b = true

abbrev ShiftRight (m n : Mask α) := Swap false false m n
abbrev ShiftLeft (m n : Mask α) := ShiftRight m.reverse n.reverse

theorem Swap.cost (h : Swap a b m n) : walk a m b = walk a n b + 2 := by
  obtain ⟨l,r,u,v,rfl,rfl,hu,hv,hl,hr⟩ := h
  rw [walk_mid,walk_mid,hl,hr,walk_prefix hu,walk_prefix hv,walk_ink hv,walk_ink hu]
  simp [ch]
  omega

theorem Swap.read (h : Swap a b m n) (c : Bool) : readSide c m = readSide c n := by
  obtain ⟨l,r,u,v,rfl,rfl,_⟩ := h
  cases c <;> simp

theorem Swap.neat (h : Swap a b m n) (hc : Neat m) : Neat n := by
  unfold Neat ins base
  rw [← h.read,← h.read]
  exact hc

theorem Swap.starts (h : ShiftRight m n) :
    Gap.starts false m = Gap.starts false n + 1 := by
  have := h.cost
  simp only [walk_cost,ch_rfl] at this
  omega


private theorem same_head (h : Same m n) (hm : hd m true = false) (hn : hd n false = false)
    (ho : Optimal false b m) (a : Bool) : walk a m b ≤ walk a n b := by
  have he := ho n h
  have hl := same_size h
  cases m with
  | nil => contradiction
  | cons z m =>
    cases n with
    | nil => simp at hl
    | cons t n =>
      obtain ⟨i,x⟩ := z
      obtain ⟨j,y⟩ := t
      simp only [hd_cons] at hm hn
      subst i j
      simp at he ⊢
      exact he

theorem marked_swap {d e f z : List α}
    (ho : Optimal a b (l++(ink true e++ink false (d++e++f))++r))
    (hc : Neat (l++(ink true e++ink false (d++e++f))++r))
    (hl : tl a l = false) (hr : hd r b = true)
    (hd : d ≠ []) (he : e ≠ []) (hu : ins l = z++d) (hn : (d++e).Nodup) :
    Optimal a b (l++(ink false (d++e++f)++ink true e)++r) ∨
      (f ≠ [] ∧ Saving false b (ink true e++r)) := by
  have sw : Swap a b (l++high d e f false false++r) (l++low d e f false false++r) :=
    ⟨l,r,e,d++e++f,by simp [high],by simp [low],he,by simp [hd],hl,hr⟩
  have ho' : Optimal a b (l++high d e f false false++r) := by simpa [high] using ho
  have hc' : Neat (l++low d e f false false++r) := sw.neat (by simpa [high] using hc)
  have hc'' : Neat ((l++ink false d)++rest e f r) := by simpa [low,rest] using hc'
  by_cases hk : f ≠ [] ∧ Saving false b (ink true e++r)
  · exact Or.inr hk
  left
  have h₀ (p q : Mask α) (s t : Bool)
      (hs : Same (l++low d e f false false++r) (p++low d e f s t++q))
      (ha : showWord p = showWord l) (hb : showWord q = showWord r) :
      walk a (l++low d e f false false++r) b ≤ walk a (p++low d e f s t++q) b := by
    obtain ⟨n,h',hw⟩ := transfer a b hd he hs ha hb
    have := ho' n h'
    rw [sw.cost] at this
    omega
  have ht : Optimal a b (l++low d e f false false++r) := by
    intro m hm
    obtain ⟨p,s,q,rfl,hp,hs,hq,hk'⟩ := separate hd he hu hn hc' hm
    rcases hk' with ⟨t,z,rfl,hz⟩|⟨hf,hh⟩
    · simpa only [low,List.append_assoc] using h₀ p z s t
        (by simpa only [low,List.append_assoc] using hm) hp hz
    · have hrest : Optimal false b (rest e f r) := by
        apply Classical.byContradiction
        intro nh
        have := saving_of_nonoptimal nh hc''.post
        apply hk
        exact ⟨hf,Saving.skip (u:=e++f) (by simpa only [rest,List.append_assoc] using this)⟩
      have h₁ : walk a (l++low d e f false false++r) b ≤
          walk a (p++ink s d++rest e f r) b := by
        simpa only [low,rest,List.append_assoc,Bool.not_false] using h₀ p r s false
          (by simpa only [low,rest,List.append_assoc,Bool.not_false] using
            same_app hs (same_refl (rest e f r))) hp rfl
      refine Nat.le_trans h₁ ?_
      rw [walk_app a b _ (rest e f r),walk_app a b _ q]
      exact Nat.add_le_add_left (same_head hq (by
        unfold rest
        rw [hd_append,hd_append,hd_ink (show e++f ≠ [] by simp [he])]) hh hrest _) _
  simpa [low] using ht

end Hughes.Gap.Shared
