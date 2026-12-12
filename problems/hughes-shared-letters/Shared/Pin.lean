import Shared.Cut

/-!
A cut after both copies of one letter and before a change of
letter fixes both source positions in every representation. This
uses local separation only, even when both letters repeat elsewhere.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem split_mask (h : showWord m = u++v) :
    ∃ p q, m = p++q ∧ showWord p = u ∧ showWord q = v := by
  let p := m.take u.length
  let q := m.drop u.length
  have hs : m = p++q := (List.take_append_drop _ _).symm
  have he : showWord p ++ showWord q = u++v := by rw [← word_append,← hs,h]
  have hl : (showWord p).length = u.length := by
    have := congrArg List.length h
    simp at this
    simp [p,this]
  exact ⟨p,q,hs,List.append_inj_left he hl,List.append_inj_right he hl⟩



private theorem pin_aux {p : Mask α}
    (h : Same (l++r) m) (hc : Neat (p++(l++r))) (he : x ≠ y)
    (hx : Ends x (showWord l)) (hy : showWord r = y::w)
    (hu : Ends x (ins (p++l))) (hv : Ends x (base (p++l))) :
    ∃ a b, m = a++b ∧ Same l a ∧ Same r b := by
  generalize heq : l.length = k
  induction k using Nat.strongRecOn generalizing l p m with
  | ind k ih =>
    have hn : l ≠ [] := by intro hl; exact hx.ne (by simp [hl])
    obtain ⟨t,z,s,n,ht,hz,hs,hh,ht',hk⟩ := piece h hc.post (by simp [hn])
    by_cases hlt : t.length < l.length
    · obtain ⟨d,rfl,rfl⟩ := extend_right ht.symm (by omega)
      have hd : showWord d ≠ [] := by
        intro e
        have := congrArg List.length e
        simp at this
        simp [this] at hlt
      have ht₀ := List.length_pos_iff.mpr ht'
      simp only [List.length_append] at heq
      have hx' : Ends x (showWord d) :=
        (show Ends x (showWord t++showWord d) by simpa using hx).post hd
      obtain ⟨a,b,rfl,ha,hb⟩ := ih d.length (by omega) (p:=p++t) hh
        (by simpa using hc) hx' (by simpa using hu) (by simpa using hv) rfl
      exact ⟨z++a,b,by simpa using hz,same_app hs ha,hb⟩
    by_cases hlen : l.length = t.length
    · have h₁ := List.append_inj_left ht hlen
      have h₂ := List.append_inj_right ht hlen
      exact ⟨z,n,hz,h₁ ▸ hs,h₂ ▸ hh⟩
    obtain ⟨d,rfl,rfl⟩ := extend_right ht (by omega)
    have hne : d ≠ [] := by intro e; simp [e] at hlen
    have hym : y ∈ showWord d := by
      cases d with
      | nil => contradiction
      | cons a d =>
        obtain ⟨c,z⟩ := a
        have : z = y := (List.cons.inj hy).1
        simp [this]
    rcases hk with ⟨z,hk⟩|⟨ht,_⟩
    · have hm := hk x (by simp [hx.mem])
      have hn := hk y (by simp [hym])
      exact (he (hm.trans hn.symm)).elim
    · exact (ht.cross (p:=p) (q:=s) (by simpa using hc) hx.mem hym he hu hv).elim

theorem pin (h : Same (l++r) m) (hc : Neat (l++r)) (he : x ≠ y)
    (hx : Ends x (showWord l)) (hy : showWord r = y::w)
    (hu : Ends x (ins l)) (hv : Ends x (base l)) :
    ∃ a b, m = a++b ∧ Same l a ∧ Same r b :=
  pin_aux (p:=[]) h hc he hx hy hu hv

end Hughes.Gap.Shared
