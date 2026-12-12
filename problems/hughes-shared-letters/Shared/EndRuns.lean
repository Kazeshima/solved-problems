import Shared.Tile

/-!
Extract the terminal two runs of a nonempty proper suffix of an
excursion. When both runs are present the final one is longer.
Their contents are aligned suffixes of a common word.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Arc (m : Mask α) :=
  ins m = base m ∧
  ∀ l r, m = l++r → l ≠ [] → r ≠ [] →
    (readSide (hd m false) r).length < (readSide (!hd m false) r).length

theorem Twin.arc (h : Twin m) : Arc m := by
  refine ⟨h.words,?_⟩
  rintro l r rfl hl hr
  rw [hd_append]
  exact h.trailing hl hr

theorem Twin.nodup (h : Twin m) : (ins m).Nodup := by
  obtain ⟨_,_,_,_,_,_,hn⟩ := h
  exact hn

theorem end_two (hh : hd m false = true) (ht : tl true m = false) :
    ∃ p e y, m = p++ink true e++ink false y ∧
      e ≠ [] ∧ y ≠ [] ∧ tl false p = false := by
  obtain ⟨q,y,rfl,hy,hq⟩ := maximal_end ht (by intro h; simp [h] at hh)
  have he : q ≠ [] := by
    intro hq
    simp [hq,hd_ink hy] at hh
  obtain ⟨p,e,rfl,he,hp⟩ := maximal_end hq he
  exact ⟨_,_,_,rfl,he,hy,hp⟩

theorem align_ends {e y : List α} (hw : u ++ e = v ++ y) (hk : e.length < y.length) :
    ∃ d, u = v++d ∧ y = d++e ∧ d ≠ [] := by
  have ht := congrArg List.length hw
  simp only [List.length_append] at ht
  obtain ⟨d,rfl,rfl⟩ := extend_right hw.symm (by omega)
  exact ⟨_,rfl,rfl,fun he => by simp [he] at hk⟩

theorem Arc.tail (h : Arc (l++m)) (hl : hd l false = true)
    (hh : hd m false = true) (ht : tl true m = false) :
    ∃ p e d, m = p++ink true e++ink false (d++e) ∧
      e ≠ [] ∧ d ≠ [] ∧ tl false p = false ∧ ins (l++p) = base (l++p)++d := by
  obtain ⟨p,e,y,rfl,he,hy,hp⟩ := end_two hh ht
  have hne : l ≠ [] := by intro hl'; simp [hl'] at hl
  have hk := h.2 (l++p) (ink true e++ink false y) (by simp) (by simp [hne])
    (by intro hem; have := congrArg List.length hem; simp [he] at this)
  rw [hd_append,hd_def hne _ false,hl] at hk
  simp at hk
  have hw : ins (l++p) ++ e = base (l++p) ++ y := by simpa [ins,base] using h.1
  obtain ⟨d,hz,rfl,hd⟩ := align_ends hw hk
  exact ⟨_,_,_,rfl,he,hd,hp,hz⟩

theorem OptionalAct.next (h : OptionalAct m) (ht : tl false m ≠ hd r false) :
    ∃ f s, m++r = ink false f++s ∧ hd s false = true := by
  rcases h with rfl|⟨n,k⟩
  · exact ⟨[],r,rfl,by simpa using Ne.symm ht⟩
  obtain ⟨f,s,hq,hs⟩ := first_run false (m++r)
  have hn : s ≠ [] := by
    intro he
    have hh : ins (m++r) ≠ [] := by simp [ins,k.both true]
    rw [hq] at hh
    simp [ins,he] at hh
  exact ⟨f,s,hq,(hd_def hn _ _).trans hs⟩

end Hughes.Gap.Shared
