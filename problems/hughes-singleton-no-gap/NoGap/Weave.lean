import NoGap.Words

/-!
# Shuffles and contiguous insertions

Weave records the two possible sources of each output letter. Insert
records bounded insertion using the slots of the companion project.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {m n : Nat}

inductive Weave : List α → List α → List α → Prop
  | empty : Weave [] [] []
  | left {a b z} (x : α) (h : Weave a b z) : Weave (x::a) b (x::z)
  | right {a b z} (x : α) (h : Weave a b z) : Weave a (x::b) (x::z)

namespace Weave

theorem swap (h : Weave u v w) : Weave v u w := by
  induction h with
  | empty => exact empty
  | left x _ ih => exact right x ih
  | right x _ ih => exact left x ih

theorem only (v : List α) : Weave [] v v := by
  induction v with
  | nil => exact empty
  | cons x v ih => exact right x ih

theorem empty_left (h : Weave [] v w) : w = v := by
  induction v generalizing w with
  | nil => cases h; rfl
  | cons x v ih =>
    cases h with
    | right _ h => exact congrArg (List.cons x) (ih h)

theorem prepend (h : Weave u v w) (a : List α) : Weave (a++u) v (a++w) := by
  induction a with
  | nil => exact h
  | cons x a ih => exact left x ih

theorem concat (h : Weave u v w) (x : α) : Weave (u++[x]) v (w++[x]) := by
  induction h with
  | empty => exact left x empty
  | left y _ ih => exact left y ih
  | right y _ ih => exact right y ih

theorem reverse (h : Weave u v w) : Weave u.reverse v.reverse w.reverse := by
  induction h with
  | empty => exact empty
  | left y _ ih => simpa only [List.reverse_cons] using ih.concat y
  | right y _ ih => simpa only [List.reverse_cons] using (ih.swap.concat y).swap

theorem length (h : Weave u v w) : w.length = u.length+v.length := by
  induction h with
  | empty => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega

theorem source (h : Weave u v w) (hx : x ∈ w) : x ∈ u ∨ x ∈ v := by
  induction h with
  | empty => simp at hx
  | left y _ ih =>
    rcases List.mem_cons.mp hx with he|ha
    · exact Or.inl (List.mem_cons.mpr (Or.inl he))
    · exact (ih ha).imp_left fun hu => List.mem_cons.mpr (Or.inr hu)
  | right y _ ih =>
    rcases List.mem_cons.mp hx with he|ha
    · exact Or.inr (List.mem_cons.mpr (Or.inl he))
    · exact (ih ha).imp_right fun hv => List.mem_cons.mpr (Or.inr hv)

theorem from_insert (h : Insert n u v w) : Weave u v w := by
  induction h with
  | zero v => exact only v
  | step a b _ ih => exact ((ih.prepend b).swap.prepend a).swap

theorem to_insert (h : Weave u v w) : ∃ n, Insert n u v w := by
  induction h with
  | empty => exact ⟨0,Insert.zero []⟩
  | left x _ ih =>
    obtain ⟨_,hi⟩ := ih
    exact ⟨_,Insert.step [] [x] hi⟩
  | right x _ ih =>
    obtain ⟨_,hi⟩ := ih
    exact ⟨_,Insert.step [x] [] hi⟩

theorem same (h : Weave (run x m) (run x n) w) : w = run x (m+n) := by
  have he := h.length
  rw [run_len,run_len] at he
  rw [← he]
  exact uniform fun _ hz => (h.source hz).elim run_mem run_mem

/-- Cut immediately before and after a distinguished occurrence from u. -/
theorem marker {a b : List α} (h : Weave u v w) (he : u = a++[x]++b) :
    ∃ l r s t, v = l++r ∧ w = s++[x]++t ∧ Weave a l s ∧ Weave b r t := by
  induction h generalizing a with
  | empty => simp at he
  | @left u v w y h ih =>
    cases a with
    | nil =>
      change y::u = x::b at he
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨[],v,[],w,rfl,rfl,empty,h⟩
    | cons z a =>
      change y::u = z::(a++[x]++b) at he
      obtain ⟨rfl,h'⟩ := List.cons.inj he
      obtain ⟨l,r,s,t,h₁,h₂,hl,hr⟩ := ih h'
      exact ⟨l,r,y::s,t,h₁,by simp [h₂],left y hl,hr⟩
  | right y _ ih =>
    obtain ⟨l,r,s,t,h₁,h₂,hl,hr⟩ := ih he
    exact ⟨y::l,r,y::s,t,by simp [h₁],by simp [h₂],right y hl,hr⟩

theorem one_letter (h : Weave [x] v w) : Insert 1 [x] v w := by
  obtain ⟨l,r,s,t,hv,hw,hl,hr⟩ := h.marker (a:=[]) (b:=[]) (x:=x) rfl
  rw [hv,hw,hl.empty_left,hr.empty_left]
  exact one _ _ _

theorem last_source (h : Weave u v (w++[x])) :
    (∃ t, u = t++[x] ∧ Weave t v w) ∨ (∃ t, v = t++[x] ∧ Weave u t w) := by
  have hh := h.reverse
  rw [List.reverse_append] at hh
  change Weave _ _ (x::w.reverse) at hh
  generalize he : u.reverse = a at hh
  generalize he' : v.reverse = b at hh
  cases hh with
  | @left s t z _ hs =>
    exact Or.inl ⟨s.reverse,List.reverse_eq_cons_iff.mp he,by
      simpa only [← he',List.reverse_reverse] using hs.reverse⟩
  | @right s t z _ hs =>
    exact Or.inr ⟨t.reverse,List.reverse_eq_cons_iff.mp he',by
      simpa only [← he,List.reverse_reverse] using hs.reverse⟩

end Weave

theorem reverse_one (h : Insert 1 u v w) : Insert 1 u.reverse v.reverse w.reverse := by
  obtain ⟨l,r,rfl,rfl⟩ := as_one h
  simpa only [List.reverse_append,List.append_assoc] using one r.reverse l.reverse u.reverse

theorem reverse_two (h : Insert 2 u v w) : Insert 2 u.reverse v.reverse w.reverse := by
  obtain ⟨l,s,r,a,b,rfl,rfl,rfl⟩ := as_two h
  simpa only [List.reverse_append,List.append_assoc] using
    two r.reverse s.reverse l.reverse b.reverse a.reverse

end Hughes.Gap
