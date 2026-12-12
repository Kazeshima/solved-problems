import ConvexPatterns.Short

/-! A distinguished triple containing zero can be collapsed to one letter. -/
namespace ConvexPatterns
open LocalConvex List
open scoped Classical
noncomputable section

variable {p q l r u v : List ℕ} {x y a b n : ℕ}

theorem split_unique (h : 0 ∉ l) (h' : 0 ∉ u)
    (e : l ++ 0::r = u ++ 0::v) : l = u ∧ r = v := by
  induction l generalizing u with
  | nil =>
    cases u with
    | nil => simpa using e
    | cons a t =>
      have : a = 0 := (cons.inj e).1.symm
      simp [this] at h'
  | cons a t ih =>
    cases u with
    | nil =>
      have : a = 0 := (cons.inj e).1
      simp [this] at h
    | cons b s =>
      simp only [mem_cons,not_or] at h h'
      obtain ⟨rfl,he⟩ := cons.inj e
      obtain ⟨hu,hr⟩ := ih h.2 h'.2 he
      exact ⟨by rw [hu],hr⟩

theorem absent (h : (l ++ 0::r).Nodup) : 0 ∉ l ∧ 0 ∉ r := by
  obtain ⟨_,hr,hd⟩ := nodup_append.mp h
  exact ⟨fun hm => hd hm (by simp),(nodup_cons.mp hr).1⟩

theorem unique_triple (h : p.Nodup) (h₁ : Triple x y p) (h₂ : Triple a b p) :
    x = a ∧ y = b := by
  obtain ⟨l,r,hl⟩ := h₁
  obtain ⟨u,v,hu⟩ := h₂
  have eq₁ : p = (l++[x]) ++ 0::y::r := by simp [hl]
  have eq₂ : p = (u++[a]) ++ 0::b::v := by simp [hu]
  obtain ⟨he,hf⟩ := split_unique (absent (eq₁ ▸ h)).1 (absent (eq₂ ▸ h)).1 (eq₁.symm.trans eq₂)
  have he' : x::l.reverse = a::u.reverse := by simpa using congrArg List.reverse he
  exact ⟨(cons.inj he').1,(cons.inj hf).1⟩

def expand (x y : ℕ) (p : List ℕ) :=
  p.flatMap (fun a => if a = 0 then [x,0,y] else [a])

theorem expand_away (x y : ℕ) (h : 0 ∉ l) : expand x y l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [mem_cons,not_or] at h
    rw [expand,flatMap_cons,if_neg (Ne.symm h.1)]
    exact congrArg (List.cons a) (ih h.2)

theorem expand_at (x y : ℕ) (h : (l++0::r).Nodup) :
    expand x y (l++0::r) = l++x::0::y::r := by
  have hl := expand_away x y (absent h).1
  have hr := expand_away x y (absent h).2
  unfold expand at *
  rw [flatMap_append,hl,flatMap_cons,hr,if_pos rfl]
  rfl

theorem collect_pair (x y : ℕ) (l r : List ℕ) :
    l++x::0::y::r ~ x::y::(l++0::r) := by
  refine perm_middle.trans (.cons x ?_)
  have h := perm_middle (a:=y) (l₁:=l++[0]) (l₂:=r)
  rw [List.append_assoc,List.append_assoc] at h
  exact h

theorem expand_inj (hp : p.Nodup) (hq : q.Nodup) (hz : 0 ∈ p) (hz' : 0 ∈ q)
    (hx : x ≠ 0) (he : expand x y p = expand x y q) : p = q := by
  obtain ⟨l,r,rfl⟩ := append_of_mem hz
  obtain ⟨u,v,rfl⟩ := append_of_mem hz'
  rw [expand_at _ _ hp,expand_at _ _ hq] at he
  have hl : 0 ∉ l++[x] := by simp [(absent hp).1,Ne.symm hx]
  have hu : 0 ∉ u++[x] := by simp [(absent hq).1,Ne.symm hx]
  obtain ⟨hf,hg⟩ := split_unique (r:=y::r) (v:=y::v) hl hu (by simpa using he)
  have hm := append_cancel_right hf
  rw [hm,(cons.inj hg).2]

end
end ConvexPatterns
