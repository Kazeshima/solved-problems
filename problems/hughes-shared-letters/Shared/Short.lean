import Shared.Ideals

/-!
No shorter adjacent jump of two is possible, without any condition
on the sources. Degree three in length at most five forces strict
alternation with all four adjacent pairs unequal.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def alt (a x b y c : α) : Mask α :=
  [(true,a),(false,x),(true,b),(false,y),(true,c)]

private theorem singleton {β : Type} {v : List β} (h : v.length = 1) :
    ∃ x, v = [x] := by
  cases v with
  | nil => contradiction
  | cons z v => exact ⟨z,by simp_all⟩

private theorem remainder {d e : List α} (hu : d ≠ []) (hv : e ≠ []) (g : List α)
    (r : Mask α) :
    starts false (ink false g++ink true d++ink false e++r) = starts false r + 1 := by
  have hh : walk false (ink false g++ink true d++ink false e++r) false =
      2 + walk false r false := by
    simp only [List.append_assoc,walk_lead,walk_prefix hu,walk_prefix hv]
    simp [ch]
    omega
  rw [walk_cost,walk_cost] at hh
  omega

theorem short_alt (hlen : m.length ≤ 5) (hs : 3 ≤ starts false m) :
    ∃ a x b y c, m = alt a x b y c := by
  obtain ⟨g,d,v,r,rfl,hd',hv,_⟩ := first_swap (show 1 < starts false m by omega)
  rw [remainder hd' hv] at hs
  obtain ⟨h,e,w,s,rfl,he,hw,ht⟩ := first_swap (show 1 < starts false r by omega)
  have hn : s ≠ [] := by intro h; simp [h] at ht
  simp only [List.length_append,ink_len] at hlen
  have := List.length_pos_iff.mpr hd'
  have := List.length_pos_iff.mpr hv
  have := List.length_pos_iff.mpr he
  have := List.length_pos_iff.mpr hw
  have := List.length_pos_iff.mpr hn
  have hg : g = [] := List.length_eq_zero_iff.mp (by omega)
  have hh : h = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨a,rfl⟩ := singleton (v:=d) (by omega)
  obtain ⟨x,rfl⟩ := singleton (v:=v) (by omega)
  obtain ⟨b,rfl⟩ := singleton (v:=e) (by omega)
  obtain ⟨y,rfl⟩ := singleton (v:=w) (by omega)
  obtain ⟨⟨t,c⟩,rfl⟩ := singleton (v:=s) (by omega)
  change t = true at ht
  subst g h t
  exact ⟨a,x,b,y,c,rfl⟩

variable {i j k : α}

theorem separated (h : 3 ≤ degree (alt i x j y k)) :
    i ≠ x ∧ x ≠ j ∧ j ≠ y ∧ y ≠ k := by
  have hh (n : Mask α) (he : Same (alt i x j y k) n) (hn : starts false n = 2) : False := by
    have := score_le n
    rw [degree_same he,degree] at h
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro ht; subst x
    exact hh [(false,i),(true,i),(true,j),(false,y),(true,k)] ⟨rfl,rfl,rfl⟩ rfl
  · intro ht; subst x
    exact hh [(true,i),(true,j),(false,j),(false,y),(true,k)] ⟨rfl,rfl,rfl⟩ rfl
  · intro ht; subst y
    exact hh [(true,i),(false,x),(false,j),(true,j),(true,k)] ⟨rfl,rfl,rfl⟩ rfl
  · intro ht; subst y
    exact hh [(true,i),(false,x),(true,j),(true,k),(false,k)] ⟨rfl,rfl,rfl⟩ rfl

theorem slot_five (h : Insert 1 [i,j,k] [x,y] w) :
    w = [i,j,k,x,y] ∨ w = [x,i,j,k,y] ∨ w = [x,y,i,j,k] := by
  obtain ⟨l,r,he,rfl⟩ := as_one h
  cases l with
  | nil => exact Or.inl (by simp_all)
  | cons z l =>
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    cases l with
    | nil => exact Or.inr (Or.inl (by simp_all))
    | cons t l =>
      obtain ⟨rfl,he''⟩ := List.cons.inj he'
      exact Or.inr (Or.inr (by simp_all))

private theorem adjacent_forms {a b : α}
    (h : l++(true,a)::(false,b)::r = alt i x j y k) :
    l++(false,b)::(true,a)::r = [(false,x),(true,i),(true,j),(false,y),(true,k)] ∨
    l++(false,b)::(true,a)::r = [(true,i),(false,x),(false,y),(true,j),(true,k)] := by
  cases l with
  | nil => simp_all [alt]
  | cons p l =>
    cases l with
    | nil => simp [alt] at h
    | cons q l =>
      cases l with
      | nil => simp_all [alt]
      | cons s l =>
        cases l with
        | nil => simp [alt] at h
        | cons z l =>
          cases l with
          | nil => simp [alt] at h
          | cons z l => simp [alt] at h

private theorem short_bound (hlen : (l++(true,x)::(false,y)::r).length ≤ 5) :
    degree (l++(true,x)::(false,y)::r) ≤ degree (l++(false,y)::(true,x)::r) + 1 := by
  apply Nat.le_of_not_gt
  intro hh
  have hp := degree_pos (l++(false,y)::(true,x)::r)
  have he : 3 ≤ degree (l++(true,x)::(false,y)::r) := by omega
  have hw : 3 ≤ starts false (l++(true,x)::(false,y)::r) := by
    have := score_le (l++(true,x)::(false,y)::r)
    unfold degree at he
    omega
  obtain ⟨i,a,j,b,k,h⟩ := short_alt hlen hw
  rw [h] at hh he
  have hb : degree (alt i a j b k) ≤ 3 := by
    have h₀ : starts false (alt i a j b k) = 3 := rfl
    have := score_le (alt i a j b k)
    unfold degree
    omega
  have h₁ := (degree_exact (l++(false,y)::(true,x)::r)).2.1
  rw [show degree (l++(false,y)::(true,x)::r) = 1 by omega] at h₁
  obtain ⟨h₂,h₃,h₄,h₅⟩ := separated he
  rcases adjacent_forms h with he'|he' <;> rw [he'] at h₁
  · have := slot_five (i:=i) (j:=j) (k:=k) (x:=a) (y:=b) (w:=[a,i,j,b,k]) h₁
    simp at this
    rcases this with z|z|z
    · exact h₂ z.1.symm
    · exact h₅ z.1
    · exact h₄ z.2.2.symm
  · have := slot_five (i:=i) (j:=j) (k:=k) (x:=a) (y:=b) (w:=[i,a,b,j,k]) h₁
    simp at this
    rcases this with z|z|z
    · exact h₃ z.1
    · exact h₂ z.1
    · exact h₂ z.1

theorem short_adjacent {c : Bool} (hlen : (l++(c,x)::(!c,y)::r).length ≤ 5) :
    degree (l++(!c,y)::(c,x)::r) ≤ degree (l++(c,x)::(!c,y)::r) + 1 := by
  cases c
  · exact short_bound (by simpa using hlen)
  · rw [← degree_reverse,← degree_reverse (l++(true,x)::(!true,y)::r)]
    simpa using short_bound (l:=r.reverse) (r:=l.reverse) (x:=x) (y:=y) (by
      simp at hlen ⊢; omega)

end Hughes.Gap.Shared
