import Shared.Solid

/-!
If the first tag after the cut changes, a complementary
excursion covers both indicated blocks in full.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

@[simp] theorem flip_ink (c : Bool) (u : List α) : flip (ink c u) = ink (!c) u := by
  induction u <;> simp [*]

theorem nd_left {d e : List α} (h : (d++e).Nodup) : d.Nodup := by
  induction d with
  | nil => simp
  | cons x d ih =>
    simp at h
    exact List.nodup_cons.mpr ⟨h.1.1,ih h.2⟩

theorem nd_right {d e : List α} (h : (d++e).Nodup) : e.Nodup := by
  induction d with
  | nil => exact h
  | cons x d ih => exact ih (List.nodup_cons.mp h).2

theorem twin_prefix {e f : List α}
    (ht : Twin m) (he : e ≠ []) (hs : ink false (e++f)++(ink true e++r) = m++n) :
    ∃ k, m = ink false (e++f)++(ink true e++k) ∧ r = k++n := by
  have hh : hd m false = false := by
    have := congrArg (fun z => hd z false) hs
    have hp : e++f ≠ [] := by simp [he]
    simp only [hd_append,hd_ink hp] at this
    exact (hd_def ht.ne _ _).trans this.symm
  have hl : tl false m ≠ false := by rw [ht.last false,hh]; simp
  obtain ⟨k,rfl,hk,_⟩ := chop hs hl
  have hb : (ins k).length = (e++f++base k).length := by
    simpa [ins,base] using congrArg List.length ht.words
  have hs' : (ink true e).length ≤ k.length := by
    have := mask_size k
    simp at hb ⊢
    omega
  obtain ⟨t,rfl,rfl⟩ := extend_right hk hs'
  exact ⟨t,rfl,rfl⟩

theorem forced_front {e f : List α}
    (h : Same (ink false (e++f)++ink true e++r) m)
    (hc : Neat (ink false (e++f)++ink true e++r))
    (he : e ≠ []) (hf : f ≠ []) (hn : e.Nodup)
    (ha : Avoid e (f++base r)) (hh : hd m false = true) :
    ∃ q, m = ink true (e++f)++ink false e++q ∧ showWord q = showWord r := by
  have hs : ∃ x y w, e++f = x::y::w ∧ x ≠ y := by
    cases e with
    | nil => contradiction
    | cons x e =>
      cases e with
      | cons y e => exact ⟨x,y,_,rfl,fun h => (List.nodup_cons.mp hn).1 (by simp [h])⟩
      | nil =>
        cases f with
        | nil => contradiction
        | cons y f =>
          exact ⟨x,y,f,rfl,fun h => ha x (by simp) (f++base r) (by simp [h])⟩
  obtain ⟨x,y,w,hw,hxy⟩ := hs
  obtain ⟨p,q,t,z,hp,hq,h₀,_,h₁,hk⟩ := piece h hc (by rw [hw]; simp)
  have ht : Twin p ∧ q = flip p := by
    rcases hk with ⟨a,ha⟩|k
    · have hsize := same_size h₀
      cases p with
      | nil => contradiction
      | cons b p =>
        cases p with
        | nil =>
          have he' : [b] = q := by
            cases q with
            | nil => simp at hsize
            | cons c q =>
              have : q = [] := by simpa using hsize.symm
              subst q
              obtain ⟨i,j⟩ := b
              obtain ⟨i',j'⟩ := c
              rcases h₀ with ⟨k₁,k₂,_⟩
              cases i <;> cases i' <;> simp_all [ins]
          have he'' := congrArg (fun t => hd t false) hp
          rw [hw] at he''
          rw [hq,← he'] at hh
          obtain ⟨i,j⟩ := b
          simp at hh he''
          simp [hh] at he''
        | cons c p =>
          rw [hw] at hp
          have h₂ := (List.cons.inj hp).1
          have h₃ := (List.cons.inj (List.cons.inj hp).2).1
          subst b c
          exact (hxy ((ha x (by simp)).trans (ha y (by simp)).symm)).elim
    · exact k
  obtain ⟨k,rfl,hkr⟩ := twin_prefix (f:=f) (r:=r) (n:=t) ht.1 he
    (by simpa only [List.append_assoc] using hp)
  rw [ht.2] at hq
  have hw' : showWord (flip k++z) = showWord r := by
    have hw'' := h.word
    rw [hq] at hw''
    simpa using hw''.symm
  exact ⟨_,by simpa using hq,hw'⟩

end Hughes.Gap.Shared
