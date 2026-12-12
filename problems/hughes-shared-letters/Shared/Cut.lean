import Shared.EndRuns
import Shared.Barrier

/-!
If both source positions have just passed x at the same time,
an excursion spanning the cut must encounter a repeated x.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Ends (x : α) (w : List α) := ∃ z, w = z++[x]

theorem Ends.ne (h : Ends x w) : w ≠ [] := by obtain ⟨_,rfl⟩ := h; simp
theorem Ends.mem (h : Ends x w) : x ∈ w := by obtain ⟨_,rfl⟩ := h; simp

theorem Ends.post (h : Ends x (u++v)) (hv : v ≠ []) : Ends x v := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨q,y,rfl⟩ := last_split v (List.length_pos_iff.mpr hv)
  have hy := congrArg List.reverse hw
  simp at hy
  exact ⟨q,by simp [hy.1]⟩

theorem Ends.nonempty {z : List α} (h : Ends x (u++v)) (hk : Avoid z u.reverse) (hx : x ∈ z) :
    v ≠ [] := by
  intro he
  subst v
  obtain ⟨p,hp⟩ := (show Ends x u by simpa using h)
  exact hk x hx p.reverse (by simp [hp])

private theorem shorter_impossible {p q : List α}
    (hu : Ends x u) (hv : Ends x v) (hw : u++p = v++q)
    (hn : (u++p).Nodup) (hs : u.length < v.length) : False := by
  obtain ⟨z,rfl,rfl⟩ := extend_right hw (by omega)
  have he : z ≠ [] := by intro h; simp [h] at hs
  obtain ⟨t,rfl⟩ := hv.post he
  obtain ⟨a,rfl⟩ := hu
  exact Once.nodup hn x a t q (by simp)

theorem end_lengths {p q : List α}
    (hu : Ends x u) (hv : Ends x v) (hw : u++p = v++q)
    (hn : (u++p).Nodup) : u.length = v.length := by
  have h₁ := shorter_impossible hu hv hw hn
  have h₂ := shorter_impossible hv hu hw.symm (hw ▸ hn)
  exact Nat.le_antisymm (Nat.le_of_not_gt h₂) (Nat.le_of_not_gt h₁)

theorem Arc.cuts (h : Arc (l++r)) (hl : l ≠ []) (hr : r ≠ []) :
    (ins l).length ≠ (base l).length := by
  have hh := h.2 l r rfl hl hr
  have he := congrArg List.length h.1
  simp only [ins,base,read_append,List.length_append] at he ⊢
  generalize hd (l++r) false = t at hh
  cases t <;> simp at hh <;> omega

theorem source_avoid (h : x ∉ showWord m) (b : Bool) : x ∉ readSide b m := by
  induction m with
  | nil => simp
  | cons z m ih =>
    obtain ⟨c,y⟩ := z
    simp at h
    rw [read_cons]
    split <;> simp [h,ih h.2]

theorem word_avoid (hu : x ∉ ins m) (hv : x ∉ base m) : x ∉ showWord m := by
  induction m with
  | nil => simp
  | cons z m ih =>
    obtain ⟨c,y⟩ := z
    cases c
    · change x ∉ y::base m at hv
      simp only [List.mem_cons,not_or] at hv
      simp [hv.1, ih hu hv.2]
    · change x ∉ y::ins m at hu
      simp only [List.mem_cons,not_or] at hu
      simp [hu.1,ih hu.2 hv]



theorem Twin.contains (h : Twin m) (hx : x ∈ showWord m) : x ∈ ins m := by
  apply Classical.byContradiction
  intro hn
  exact word_avoid hn (by rw [← h.words]; exact hn) hx

theorem Twin.cross {p q : Mask α}
    (h : Twin (l++r)) (hc : Neat (p++(l++r)++q))
    (hl : x ∈ showWord l) (hr : y ∈ showWord r) (he : x ≠ y)
    (hu : Ends x (ins (p++l))) (hv : Ends x (base (p++l))) : False := by
  have hx : x ∈ ins (l++r) := h.contains (by simp [hl])
  have hy : y ∈ ins (l++r) := h.contains (by simp [hr])
  have hm : Mixed (ins (l++r)) := ⟨x,hx,y,hy,he⟩
  have h₁ : ins (p++(l++r)++q) = ins p++ins (l++r)++ins q := by simp [ins]
  have h₂ : base (p++(l++r)++q) = base p++ins (l++r)++base q := by rw [h.words]; simp [base]
  obtain ⟨hn,_,_,hp,hq⟩ := hc h₁ h₂ hm
  have ha : Ends x (ins p++ins l) := by simpa [ins] using hu
  have hb : Ends x (base p++base l) := by simpa [base] using hv
  have hw : ins l++ins r = base l++base r := by simpa [ins,base] using h.words
  have hh := end_lengths (ha.post (ha.nonempty hp hx)) (hb.post (hb.nonempty hq hx))
    hw (by simpa [ins] using hn)
  exact h.arc.cuts (by intro h; simp [h] at hl) (by intro h; simp [h] at hr) hh

end Hughes.Gap.Shared
