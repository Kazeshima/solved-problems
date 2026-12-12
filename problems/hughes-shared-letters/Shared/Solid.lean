import Shared.Pin

/-!
Forcing single-source blocks near a fixed cut. If both words start
at the same letter, one source must supply the entire output prefix
until its next occurrence.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {b : Bool}

theorem solid_start (hw : showWord m = x::w) (ha : x ∉ w)
    (hu : ins (m++n) = x::u) (hv : base (m++n) = x::v) :
    ∃ b, m = ink b (x::w) := by
  cases m with
  | nil => simp at hw
  | cons z m =>
    rcases z with ⟨b,t⟩
    obtain ⟨he,h⟩ : t = x ∧ showWord m = w := List.cons.inj hw
    subst t w
    have hh : readSide (!b) m = [] := by
      have hl : ∃ q, readSide (!b) m ++ readSide (!b) n = x::q := by
        cases b
        · exact ⟨_,by simpa [ins] using hu⟩
        · exact ⟨_,by simpa [base] using hv⟩
      obtain ⟨q,hq⟩ := hl
      have hk := source_avoid ha (!b)
      cases h' : readSide (!b) m with
      | nil => rfl
      | cons a t =>
        rw [h'] at hk hq
        have := (List.cons.inj hq).1
        exact (hk (by simp [this])).elim
    have eq := ink_of_read_empty hh
    have he := congrArg showWord eq
    rw [word_ink] at he
    exact ⟨b,by rw [he, ink_cons, ← eq]⟩

theorem solid_end (hw : showWord m = w) (hne : w ≠ []) (hd : w.Nodup)
    (hu : ins (l++m) = u++w) (hv : base (l++m) = v++w) :
    ∃ b, m = ink b w := by
  cases he : w.reverse with
  | nil => simp [hne] at he
  | cons y q =>
    have hy : y ∉ q := (List.nodup_cons.mp (by rw [← he]; simpa [List.Nodup,List.pairwise_reverse,ne_comm] using hd : (y::q).Nodup)).1
    have h₁ : ins (m.reverse++l.reverse) = y::(q++u.reverse) := by
      have := congrArg List.reverse hu
      simpa [ins,he] using this
    have h₂ : base (m.reverse++l.reverse) = y::(q++v.reverse) := by
      have := congrArg List.reverse hv
      simpa [base,he] using this
    obtain ⟨b,hb⟩ := solid_start (by simp [hw,he] : showWord m.reverse = y::q) hy h₁ h₂
    rw [← he] at hb
    exact ⟨b,by simpa using congrArg List.reverse hb⟩

theorem solid_avoid (hw : showWord m = w) (b : Bool)
    (h : Avoid w (readSide b (m++n))) : m = ink (!b) w := by
  have he : readSide b m = [] := by
    cases hm : readSide b m with
    | nil => rfl
    | cons x r =>
      have hx : x ∈ readSide b m := by simp [hm]
      have hh : x ∈ w := by
        apply Classical.byContradiction
        intro he
        exact source_avoid (by rw [hw]; exact he : x ∉ showWord m) b hx
      exact (h x hh (r++readSide b n) (by simp [hm])).elim
  have eq := ink_of_read_empty (b:=!b) (by simpa using he : readSide (!(!b)) m = [])
  have hh := congrArg showWord eq
  rw [word_ink,hw] at hh
  exact eq.trans (congrArg (ink (!b)) hh.symm)

theorem solid_double {e : List α} (hw : showWord m = e) (hv : showWord l = e)
    (hu : ins (m++l++n) = e++u) (hb : base (m++l++n) = e++v)
    (he : e ≠ []) (hn : e.Nodup) (ha : Avoid e u) (hc : Avoid e v) :
    ∃ b, m = ink b e ∧ l = ink (!b) e := by
  have hm : ∃ b, m = ink b e := by
    cases e with
    | nil => contradiction
    | cons y e =>
      exact solid_start hw (List.nodup_cons.mp hn).1
        (by simpa [List.append_assoc] using hu : ins (m++(l++n)) = (y::e)++u)
        (by simpa [List.append_assoc] using hb : base (m++(l++n)) = (y::e)++v)
  obtain ⟨b,rfl⟩ := hm
  refine ⟨b,rfl,solid_avoid (n:=n) hv b ?_⟩
  cases b
  · have eq : base (l++n) = v := by simpa [base,List.append_assoc] using hb
    exact (show Avoid e (base (l++n)) by rw [eq]; exact hc)
  · have eq : ins (l++n) = u := by simpa [ins,List.append_assoc] using hu
    exact (show Avoid e (ins (l++n)) by rw [eq]; exact ha)

theorem adjacent_double {e : List α}
    (hs : Same (ink false e++ink true e++r) m) (he : e ≠ [])
    (hn : e.Nodup) (ha : Avoid e (ins r)) (hc : Avoid e (base r)) :
    ∃ t q, m = ink t e++ink (!t) e++q ∧ showWord q = showWord r := by
  have hh : showWord m = (e++e)++showWord r := by simpa using hs.word.symm
  obtain ⟨p,q,rfl,hp,hq⟩ := split_mask hh
  obtain ⟨i,j,rfl,hi,hj⟩ := split_mask hp
  have hu : ins (i++j++q) = e++ins r := by simpa [ins] using hs.left.symm
  have hv : base (i++j++q) = e++base r := by simpa [base] using hs.right.symm
  obtain ⟨t,rfl,rfl⟩ := solid_double hi hj hu hv he hn ha hc
  exact ⟨_,_,rfl,hq⟩

end Hughes.Gap.Shared
