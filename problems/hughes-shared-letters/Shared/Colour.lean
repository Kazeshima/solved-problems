import Shared.Local

/-!
Comparison at the end of the first constant run in the output.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {b : Bool}

def Pure (x : α) (w : List α) := ∀ y ∈ w, y = x

theorem Pure.tail (h : Pure x (y::w)) : Pure x w :=
  fun _ hz => h _ (List.mem_cons_of_mem _ hz)

theorem Pure.append (h : Pure x u) (k : Pure x v) : Pure x (u++v) := by
  intro z hz
  rcases List.mem_append.mp hz with h'|h'
  · exact h _ h'
  · exact k _ h'

theorem Pure.pre (h : Pure x (u++v)) : Pure x u :=
  fun z hz => h z (List.mem_append_left _ hz)

theorem Pure.post (h : Pure x (u++v)) : Pure x v :=
  fun z hz => h z (List.mem_append_right _ hz)

theorem Pure.eq (h : Pure x u) (k : Pure x v) (e : u.length = v.length) : u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp e.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      have ha := h a (by simp)
      have hb := k b (by simp)
      rw [ih h.tail k.tail (by simpa using e), ha, hb]

theorem Pure.read (h : Pure x (showWord m)) (b : Bool) : Pure x (readSide b m) := by
  induction m with
  | nil => exact fun _ h => by simp at h
  | cons z m ih =>
    rcases z with ⟨c,y⟩
    rw [read_cons]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hh
      · exact h _ (by simp)
      · exact ih h.tail a hh
    · exact ih h.tail

theorem Pure.snoc (h : Pure x u) (ne : u ≠ []) : ∃ t, u = t ++ [x] := by
  obtain ⟨t,z,rfl⟩ := last_split u (List.length_pos_iff.mpr ne)
  have := h z (by simp)
  exact ⟨t,by rw [this]⟩

private theorem monochrome_order (h : a ++ (y::s) = u ++ v)
    (hu : Pure x u) (ne : x ≠ y) : u.length ≤ a.length := by
  apply Classical.byContradiction
  intro ht
  obtain ⟨w,rfl,hw⟩ := extend_right h (by omega)
  cases w with
  | nil => simp at ht
  | cons z w =>
    have hz : y = z := (List.cons.inj hw).1
    exact ne ((hu z (by simp)).symm.trans hz.symm)

private theorem monochrome_order' (h : Same (l++(b,y)::m) (r++n))
    (hr : Pure x (showWord r)) (ne : x ≠ y) :
    (readSide b r).length ≤ (readSide b l).length :=
  monochrome_order (s:=readSide b m) (v:=readSide b n)
    (by simpa using same_read h b) (hr.read _) ne

theorem same_prefix (h : Same (l++m) (r++n)) (e : showWord l = showWord r)
    (b : Bool) (k : (readSide b l).length = (readSide b r).length) :
    Same l r ∧ Same m n := by
  have he : l.length = r.length := by simpa using congrArg List.length e
  have hu : (ins l).length = (ins r).length := by
    have := mask_size l
    have := mask_size r
    cases b
    · change (base l).length = (base r).length at k
      omega
    · exact k
  have hv : (base l).length = (base r).length := by
    have := mask_size l
    have := mask_size r
    omega
  have ueq : ins l ++ ins m = ins r ++ ins n := by simpa [ins] using h.left
  have veq : base l ++ base m = base r ++ base n := by simpa [base] using h.right
  have h' : Same l r := ⟨e,List.append_inj_left ueq hu,List.append_inj_left veq hv⟩
  exact ⟨h',same_cancel h h'⟩

private theorem forces_edge (h : Same (l++(b,y)::m) (r++n)) (e : showWord l = showWord r)
    (hl : Pure x (showWord l)) (ne : x ≠ y) (hn : ¬ Same l r) :
    ∃ t s, Pure x t ∧ readSide b (l++(b,y)::m) = t++x::y::s := by
  have hr : Pure x (showWord r) := e ▸ hl
  have ho := monochrome_order' h hr ne
  have hk : readSide b l ≠ [] := by
    intro he
    apply hn
    exact (same_prefix h e b (by rw [he,List.length_nil] at ho ⊢; omega)).1
  obtain ⟨t,ht⟩ := (hl.read b).snoc hk
  exact ⟨t,readSide b m,by have hp := hl.read b; rw [ht] at hp; exact hp.pre,by simp [ht]⟩

private theorem from_edges (hu : ∃ t s, Pure x t ∧ u = t++x::y::s)
    (hv : ∃ t s, Pure x t ∧ v = t++x::y::s) (hc : Protected u v) (ne : x ≠ y) :
    Aligned u v := by
  obtain ⟨p,s,hp,rfl⟩ := hu
  obtain ⟨q,t,hq,rfl⟩ := hv
  obtain ⟨_,_,_,ha,hb⟩ := hc (p:=p) (q:=q) (r:=s) (s:=t)
    (by simp) (by simp) (.two ne [])
  have hh (w : List α) (hw : Pure x w) (he : Avoid [x,y] w.reverse) : w = [] := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,rfl⟩ := hw.snoc hn
    exact he x (by simp) z.reverse (by simp)
  have := hh p hp ha
  have := hh q hq hb
  subst p q
  exact hc.aligned ne

theorem distinct_start (h : Same (l++m) (r++n)) (e : showWord l = showWord r)
    (hl : Pure x (showWord l)) (hend : ∀ c, m ≠ (c,x)::m.tail)
    (hc : Neat (l++m)) (hn : ¬ Same l r) :
    Aligned (ins (l++m)) (base (l++m)) := by
  have hw : showWord m = showWord n :=
    List.append_cancel_left (by simpa only [word_append,e] using h.word :
      showWord r ++ showWord m = showWord r ++ showWord n)
  cases m with
  | nil =>
    cases n with
    | nil => exact (hn (by simpa using h)).elim
    | cons => simp at hw
  | cons z m =>
    rcases z with ⟨a,y⟩
    cases n with
    | nil => simp at hw
    | cons z n =>
      rcases z with ⟨b,t⟩
      have et : y = t := (List.cons.inj hw).1
      subst t
      have ne : x ≠ y := by
        intro he
        exact hend a (by simp [he])
      have hr : Pure x (showWord r) := e ▸ hl
      have hab : a ≠ b := by
        rintro rfl
        have h₁ := monochrome_order' h hr ne
        have h₂ := monochrome_order' h.symm hl ne
        exact hn (same_prefix h e _ (Nat.le_antisymm h₂ h₁)).1
      have h₁ := forces_edge h e hl ne hn
      have h₂ := forces_edge h.symm e.symm hr ne (fun ha => hn ha.symm)
      rw [same_read h.symm b] at h₂
      cases a <;> cases b
      · contradiction
      · exact from_edges h₂ h₁ hc ne
      · exact from_edges h₁ h₂ hc ne
      · contradiction

end Hughes.Gap.Shared
