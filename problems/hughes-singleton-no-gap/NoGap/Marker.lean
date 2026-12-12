import NoGap.Interval
import NoGap.Tails

/-!
# No gaps with an exceptional terminal or initial letter

The base is arbitrary. A terminal marker has its own cost of one, and
its preceding x-run pays at most once per non-x base letter. Every
positive cost strictly below that upper bound is attained.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {p d n : Nat}

theorem terminal_witness [DecidableEq α] (hne : x ≠ y)
    (hp : d < p) (hv : d < other x v) :
    Attained (run x p++[y]) v (d+1) := by
  by_cases ht : v.getLast? = some y
  · obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp ht
    by_cases ha : a.getLast? = some y
    · obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp ha
      obtain ⟨t,hh⟩ := expand_early x _ hp (Nat.le_of_lt hv)
      exact ⟨_,hh.forced_exact (Or.inr ⟨⟨b,by simp⟩,⟨t,rfl⟩,hne⟩)⟩
    · have h' : d ≤ other x a := by
        simp [other,Ne.symm hne] at hv
        omega
      obtain ⟨_,hh⟩ := expand_early x _ hp h'
      exact ⟨_,hh.pair_exact ha hne⟩
  · obtain ⟨_,hh⟩ := expand_early x _ hp (Nat.le_of_lt hv)
    exact ⟨_,hh.forced_exact (Or.inl ht)⟩

theorem terminal_interval (h : Attained (run x p++[y]) v n) :
    ∀ k, 0 < k → k ≤ n → Attained (run x p++[y]) v k := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [← run_end] at h ⊢
    exact one_common_interval
      (fun _ ha _ _ hb _ => (run_mem ha).trans (run_mem hb).symm) h
  intro k hk hkn
  by_cases he : k=n
  · subst k
    exact h
  obtain ⟨w,hw⟩ := h
  have hh := terminal_bound hw
  cases k with
  | zero => omega
  | succ k => exact terminal_witness hxy (by omega) (by omega)

theorem append_group (h : Insert n u v w) (a b : List α) :
    Insert (n+1) (u++a) (v++b) (w++a++b) := by
  induction h with
  | zero => simpa using one _ b a
  | step c e _ ih =>
    simpa only [List.append_assoc] using Insert.step c e ih

theorem reverse_insert (h : Insert n u v w) :
    Insert n u.reverse v.reverse w.reverse := by
  induction h with
  | zero => exact Insert.zero _
  | step a b _ ih =>
    simpa only [List.reverse_append,List.append_assoc] using append_group ih b.reverse a.reverse

theorem Attained.reverse (h : Attained u v n) : Attained u.reverse v.reverse n := by
  obtain ⟨w,hp,hw,hm⟩ := h
  refine ⟨w.reverse,hp,reverse_insert hw,?_⟩
  intro j hj h'
  exact hm j hj (by simpa using reverse_insert h')

theorem initial_interval (h : Attained ([y]++run x p) v n) :
    ∀ k, 0 < k → k ≤ n → Attained ([y]++run x p) v k := by
  intro k hk hkn
  have h' : Attained (run x p++[y]) v.reverse n := by simpa using h.reverse
  simpa using (terminal_interval h' k hk hkn).reverse

end Hughes.Gap
