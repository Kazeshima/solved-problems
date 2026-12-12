import NoGap.Probe

/-!
# Necessity for a unary base
-/

namespace Hughes.Gap
variable {α : Type} {x : α} {u : List α} {n : Nat}

theorem commute_run (hn : 0 < n) (h : u++run x n = run x n++u) : u = run x u.length := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he : x = y := by
        simpa [run_succ] using congrArg List.head? h.symm
      subst y
      have hh : u++run x (n+1) = run x (n+1)++u := by
        change x :: (u++run x (n+1)) = run x (n+1)++(x::u) at h
        have h' : run x (n+1)++(x::u) = x :: (run x (n+1)++u) := by
          calc
            _ = (run x (n+1)++[x])++u := (List.append_assoc _ _ _).symm
            _ = ([x]++run x (n+1))++u := congrArg (fun z => z++u) (run_swap x (n+1) 1)
            _ = _ := rfl
        rw [h'] at h
        exact (List.cons.inj h).2
      rw [List.length_cons,run_succ,← ih hh]

private theorem first_other (x : α) (u : List α) :
    u = run x u.length ∨ ∃ p y t, x ≠ y ∧ u = run x p++[y]++t := by
  induction u with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    by_cases h : x = a
    · subst a
      rcases ih with he|⟨p,y,t,hn,he⟩
      · exact Or.inl (by rw [List.length_cons,run_succ,← he])
      · exact Or.inr ⟨p+1,y,t,hn,by rw [run_succ,List.cons_append,List.cons_append,he]⟩
    · exact Or.inr ⟨0,a,u,h,rfl⟩

theorem Stalled.unary (h : Stalled u (run x n)) : Shape u (run x n) := by
  by_cases hn : n = 0
  · subst n
    exact Shape.emptyBase _
  rcases first_other x u with he|⟨p,y,t,hxy,he⟩
  · rw [he]
    exact Shape.uniform _ _ _
  rw [he] at h ⊢
  obtain ⟨a,b,hv,ha,hb⟩ := bare h
  obtain ⟨h₁,h₂,hl⟩ := split_run hv.symm
  have ha₀ : a.length = 0 := by
    apply Classical.byContradiction
    intro ht
    have hh := commute_run (by omega : 0 < a.length)
      (by rw [← h₁]; exact ha : (run x p++[y])++run x a.length = run x a.length++(run x p++[y]))
    apply hxy
    exact (run_mem (x:=x) (z:=y) (n:=(run x p++[y]).length) (by rw [← hh]; simp)).symm
  have ht := commute_run (by omega : 0 < b.length)
    (by rw [← h₂]; exact hb.symm : t++run x b.length = run x b.length++t)
  rw [ht]
  exact Shape.marker _ _ _ _ _

end Hughes.Gap
