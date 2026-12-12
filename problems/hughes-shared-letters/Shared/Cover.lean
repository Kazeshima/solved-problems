import Shared.Plan
import Shared.Runs

/-!
Inside a monochromatic piece with at least four runs of labels,
interchange the middle two of the first four to obtain a strict
saving in any context. For two or three runs, either two-block
order is available. These suffice for all boundary costs.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

private theorem loose_four (b : Bool) (u v w : List α) (r : Mask α)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hr : hd r (!b) = !b) (hn : r ≠ []) (pv : Pure x v) (pw : Pure x w) :
    Loose (ink b u ++ (ink (!b) v ++ (ink b w ++ r))) := by
  intro a c
  have pm : Plan (ink (!b) v ++ ink b w) (ink b w ++ ink (!b) v) := by
    simpa using Plan.pair hv hw pv pw (!b)
  have he := ((Plan.refl (ink b u)).append pm).append (Plan.refl r)
  refine ⟨ink b u ++ (ink b w ++ (ink (!b) v ++ r)),by simpa using he,?_⟩
  have hr' := hd_def hn c (!b)
  rw [hr] at hr'
  simp only [← List.append_assoc]
  rw [walk_app' a c _ r, walk_app' a c _ r, hr']
  simp [List.append_assoc,walk_prefix hu,walk_prefix hv,walk_ink hw,
    walk_prefix hw,walk_ink hv]

private theorem covers_three (b : Bool) (u v w : List α)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (pu : Pure x u) (pv : Pure x v) (pw : Pure x w)
    (h : Same (ink b u ++ (ink (!b) v ++ ink b w)) n) :
    Covers (ink b u ++ (ink (!b) v ++ ink b w)) n := by
  have h₁ : readSide b n ≠ [] := by rw [← same_read h]; simp [hu]
  have h₂ : readSide (!b) n ≠ [] := by rw [← same_read h]; simp [hv]
  have pn : Plan (ink (!b) v ++ ink b w) (ink b w ++ ink (!b) v) := by
    simpa using Plan.pair hv hw pv pw (!b)
  left
  intro a c
  rcases walk_order h₁ h₂ (u:=u++w) (by simp [hu]) hv a c with h'|h'
  · exact ⟨_,by simpa using (Plan.refl (ink b u)).append pn,h'⟩
  · exact ⟨_,by simpa using (Plan.pair hu hv pu pv b).append (Plan.refl (ink b w)),h'⟩

private theorem covers_two (b : Bool) (u v : List α) (hu : u ≠ []) (hv : v ≠ [])
    (pu : Pure x u) (pv : Pure x v)
    (h : Same (ink b u ++ ink (!b) v) n) :
    Covers (ink b u ++ ink (!b) v) n := by
  have h₁ : readSide b n ≠ [] := by rw [← same_read h]; simp [hu]
  have h₂ : readSide (!b) n ≠ [] := by rw [← same_read h]; simp [hv]
  left
  intro a c
  rcases walk_order h₁ h₂ hu hv a c with h'|h'
  · exact ⟨_,.refl _,h'⟩
  · exact ⟨_,.pair hu hv pu pv b,h'⟩

theorem covers_pure (h : Same m n) (hp : Pure x (showWord m)) : Covers m n := by
  by_cases hn : m = []
  · subst m
    have := (same_size h).symm
    rw [List.length_eq_zero_iff.mp this]
    exact .refl _
  generalize hs : hd m false = b
  obtain ⟨u,l,rfl,hu,hl⟩ := maximal_run hs hn
  simp only [word_append,word_ink] at hp
  by_cases he : l = []
  · subst l
    simp only [List.append_nil] at h ⊢
    have hne : readSide (!b) n = [] := by rw [← same_read h]; simp
    have he := ink_of_read_empty hne
    rw [← same_read h b] at he
    simp at he
    rw [he]
    exact .refl _
  obtain ⟨v,r,rfl,hv,hr⟩ := maximal_run hl he
  rw [Bool.not_not] at hr
  simp only [word_append,word_ink] at hp
  by_cases he : r = []
  · subst r
    simp only [List.append_nil] at h ⊢
    exact covers_two b _ _ hu hv hp.pre hp.post.pre h
  obtain ⟨w,r,rfl,hw,hr⟩ := maximal_run hr he
  simp only [word_append,word_ink] at hp
  by_cases he : r = []
  · subst r
    simp only [List.append_nil] at h ⊢
    exact covers_three b _ _ _ hu hv hw hp.pre hp.post.pre hp.post.post.pre h
  exact Or.inr (loose_four b _ _ _ _ hu hv hw hr he hp.post.pre hp.post.post.pre)

theorem covers (h : Same m n) (hc : Neat m) : Covers m n := by
  generalize ht : m.length = k
  induction k using Nat.strongRecOn generalizing m n with
  | ind k ih =>
    cases m with
    | nil =>
      have := (same_size h).symm
      rw [List.length_eq_zero_iff.mp this]
      exact .refl _
    | cons z m =>
      cases n with
      | nil => have := same_size h; simp at this
      | cons t n =>
        rcases z with ⟨b,x⟩
        rcases t with ⟨d,y⟩
        have hxy : x = y := (List.cons.inj h.word).1
        subst y
        rcases bool_cases d b with e|e <;> subst d
        · have hs : Same m n := same_cancel (l:=[(b,x)]) (m:=[(b,x)]) h (same_refl _)
          exact (Covers.refl [(b,x)]).append (ih m.length (by simp at ht; omega) hs hc.cons rfl)
        · obtain ⟨s,t,p,q,h₁,h₂,hs,hp,hn,k⟩ := split_step h hc
          have hlt : p.length < ((b,x)::m).length := by
            rw [h₁,List.length_append]
            have := List.length_pos_iff.mpr hn
            omega
          rw [h₁] at hc
          have h' := ih p.length (by omega) hp hc.post rfl
          rw [h₁,h₂]
          rcases k with hx|⟨ht,rfl⟩
          · exact (covers_pure hs hx).append h'
          · exact (Plan.twin ht hn).covers.append h'

end Hughes.Gap.Shared
