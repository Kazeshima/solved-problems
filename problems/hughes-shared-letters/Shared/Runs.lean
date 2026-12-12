import Shared.Action

/-!
Run decomposition and elementary bounds for a segment containing
both labels.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem first_run (b : Bool) (m : Mask α) :
    ∃ u r, m = ink b u ++ r ∧ hd r (!b) = !b := by
  induction m with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    by_cases h : c = b
    · subst c
      obtain ⟨u,r,rfl,hr⟩ := ih
      exact ⟨x::u,r,rfl,hr⟩
    · refine ⟨[],_,rfl,?_⟩
      cases b <;> cases c <;> simp_all

theorem maximal_run (h : hd m a = b) (e : m ≠ []) :
    ∃ u r, m = ink b u ++ r ∧ u ≠ [] ∧ hd r (!b) = !b := by
  obtain ⟨u,r,rfl,k⟩ := first_run b m
  refine ⟨u,r,rfl,?_,k⟩
  rintro rfl
  change r ≠ [] at e
  change hd r a = b at h
  rw [hd_def e a _,k] at h
  simp at h

theorem maximal_end (h : tl a m = b) (e : m ≠ []) :
    ∃ l u, m = l ++ ink b u ∧ u ≠ [] ∧ tl (!b) l = !b := by
  obtain ⟨u,r,he,hu,hr⟩ := maximal_run (show hd m.reverse a = b from h) (by simpa)
  exact ⟨r.reverse,u.reverse,by simpa using congrArg List.reverse he,by simpa,
    by simpa using hr⟩

theorem ink_of_read_empty (h : readSide (!b) m = []) : m = ink b (readSide b m) := by
  induction m with
  | nil => rfl
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    by_cases e : c = b
    · subst c
      simp at h
      simp [← ih h]
    · cases b <;> cases c <;> simp_all

theorem walk_ge (a b : Bool) (m : Mask α) : ch a b ≤ walk a m b := by
  induction m generalizing a with
  | nil => exact Nat.le_refl _
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    rw [walk_cons]
    have := ih c
    cases a <;> cases b <;> cases c <;> simp [ch] at * <;> omega

theorem walk_return (h : readSide (!b) m ≠ []) : 2 ≤ walk b m b := by
  induction m with
  | nil => contradiction
  | cons z m ih =>
    rcases z with ⟨c,x⟩
    by_cases e : c = b
    · subst c
      simp at h
      simpa using ih h
    · have h' := walk_ge c b m
      rw [walk_cons]
      cases b <;> cases c <;> simp_all [ch] <;> omega

theorem walk_order (hu : readSide b m ≠ []) (hv : readSide (!b) m ≠ [])
    (he : u ≠ []) (hf : v ≠ []) (a c : Bool) :
    walk a (ink b u ++ ink (!b) v) c ≤ walk a m c ∨
    walk a (ink (!b) v ++ ink b u) c ≤ walk a m c := by
  rw [walk_two he hf,walk_prefix hf,walk_ink he]
  have h₁ := walk_ge a c m
  have h₂ := walk_return hv
  have h₃ := walk_return (b:=!b) (m:=m) (by simpa using hu)
  cases a <;> cases b <;> cases c <;> simp [ch] at * <;> omega

theorem pair_walk (h : u ≠ []) (k : v ≠ []) (l r : Mask α) (a b c : Bool) :
    walk a (l++ink b u++ink (!b) v++r) c ≤
      walk a (l++ink (!b) v++ink b u++r) c + 2 := by
  rw [List.append_assoc l (ink b u), List.append_assoc l (ink (!b) v),
    walk_mid,walk_mid,walk_two h k,walk_prefix k,walk_ink h]
  have h₁ := ch_le (tl a l) b
  have h₂ := ch_le (!b) (hd r c)
  rw [ch_not']
  omega

end Hughes.Gap.Shared
