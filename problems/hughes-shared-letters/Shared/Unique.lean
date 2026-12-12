import Shared.Delay

/-!
A shared word with two different adjacent letters propagates
uniqueness along its entire length, even in larger contexts.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {b : Bool}

def Fresh (s u v : List α) := ∀ x ∈ s, Once x u ∧ Once x v

theorem fresh_chain {p q a c : List α}
    (hu : u = p++x::(w++a)) (hv : v = q++x::(w++c))
    (h : Clean u v) (hx : Once x u ∧ Once x v) :
    Fresh (x::w) u v := by
  induction w generalizing x p q with
  | nil =>
    intro y hy
    have := (by simpa using hy : y = x)
    exact this.symm ▸ hx
  | cons y w ih =>
    have ne : x ≠ y := by
      intro he
      subst y
      exact hx.1 p [] _ hu
    have hs := h (x:=x) (y:=y) ⟨p,w++a,hu⟩ ⟨q,w++c,hv⟩ ne
    have ht := ih (x:=y) (p:=p++[x]) (q:=q++[x]) (by simpa)
      (by simpa) hs.2.2
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact ht z hz

theorem fresh_common {p q a c : List α}
    (hu : u = p++w++a) (hv : v = q++w++c)
    (h : Clean u v) (hm : Mixed w) : Fresh w u v := by
  induction w generalizing p q with
  | nil => simp [Mixed] at hm
  | cons x w ih =>
    cases w with
    | nil => simp [Mixed] at hm
    | cons y w =>
      by_cases he : x = y
      · subst y
        have hm' : Mixed (x::w) := by simpa [Mixed] using hm
        have hh := ih (p:=p++[x]) (q:=q++[x]) (by simpa using hu) (by simpa using hv) hm'
        exact ((hh x (by simp)).1 p [] (w++a) (by simpa using hu)).elim
      have hs := h (x:=x) (y:=y) ⟨p,w++a,by simpa using hu⟩ ⟨q,w++c,by simpa using hv⟩ he
      exact fresh_chain (a:=a) (c:=c) (p:=p) (q:=q) (by simpa using hu) (by simpa using hv)
        h ⟨hs.1,hs.2.1⟩

private theorem once_avoid {p : List α} (hu : u = p++w++v)
    (h : ∀ x ∈ w, Once x u) : Avoid w v := by
  rintro x hx t rfl
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  exact h x (by simp) (p++a) b t (by simpa using hu)

private theorem once_avoid_rev {p : List α} (hu : u = p++w++v)
    (h : ∀ x ∈ w, Once x u) : Avoid w p.reverse := by
  have hh : Avoid w.reverse p.reverse := once_avoid
    (p:=v.reverse) (u:=u.reverse) (by simp [hu]) (fun x hx => (h x (by simpa using hx)).rev)
  simpa [Avoid] using hh

theorem Clean.protected (h : Clean u v) : Protected u v := by
  intro p q z r s hu hv hm
  have f := fresh_common hu hv h hm
  have h₁ := fun x hx => (f x hx).1
  have h₂ := fun x hx => (f x hx).2
  refine ⟨?_,once_avoid hu h₁,once_avoid hv h₂,once_avoid_rev hu h₁,once_avoid_rev hv h₂⟩
  have hz : ∀ x ∈ z, Once x z := by
    intro x hx
    have := h₁ x hx
    rw [hu] at this
    exact this.pre.post
  clear h₁ h₂ f hu hv hm
  induction z with
  | nil => simp
  | cons x z ih =>
    exact List.nodup_cons.mpr ⟨(hz x (by simp)).first,
      ih (fun y hy => (show Once y ([x]++z) from hz y (by simp [hy])).post)⟩

theorem Burst.balance {k : Nat} (h : Burst b k m) :
    (readSide (!b) m).length = k + (readSide b m).length := by
  induction h with
  | stop => rfl
  | push _ _ ih => simp; omega
  | pop _ _ ih => simp; omega

theorem Burst.trailing {k : Nat} (h : Burst b k m)
    (hm : m = l++r) (hne : r ≠ []) :
    (readSide b r).length < (readSide (!b) r).length := by
  induction h generalizing l with
  | stop =>
    have he := hm.symm
    simp [hne] at he
  | push x h ih =>
    cases l with
    | nil =>
      simp only [List.nil_append] at hm
      subst r
      have := h.balance
      simp
      omega
    | cons z l => exact ih (List.cons.inj hm).2
  | pop x h ih =>
    cases l with
    | nil =>
      simp only [List.nil_append] at hm
      subst r
      have := h.balance
      simp
      omega
    | cons z l => exact ih (List.cons.inj hm).2

end Hughes.Gap.Shared
