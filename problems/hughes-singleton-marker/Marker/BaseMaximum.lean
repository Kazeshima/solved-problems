import Marker.Interval

/-!
# Maximum degree with an internal base marker

A maximum masked by a base marker has an extra run on each side.
When p and q are positive, full degree p+q+2 requires one additional
non-x letter in each of the two outer contexts of the window.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r s t v w : List α} {p q n : Nat} [DecidableEq α]

theorem Place.base_bounds (h : Place x y p q v w l r s t)
    (he : Exact n v (run x p++[y]++run x q) w) {d e : Nat}
    (hd : Expansion x l s p d) (hr : Expansion x r t q e) :
    n ≤ min (d+1) (max 1 (other x l)) + min (e+1) (max 1 (other x r)) := by
  obtain ⟨i,hi,hi',ha⟩ := hd.dual_slots
  obtain ⟨j,hj,hj',hb⟩ := hr.dual_slots
  have hh := base_join ha hb y
  rw [← h.input,← h.output] at hh
  by_cases hn : 0 < i+j
  · have := he.2.2 _ hn hh
    omega
  · rw [show i+j=0 by omega] at hh
    have hc : ∀ {a b c : List α}, Insert 0 a b c → Insert 1 a b c := by
      intro a b c h₀
      cases h₀
      simpa using one [] b []
    have := he.2.2 1 (by decide) (hc hh)
    omega

theorem Place.base_upper (h : Place x y p q v w l r s t)
    (he : Exact n v (run x p++[y]++run x q) w) :
    n ≤ p+q+2 ∧ n ≤ max 1 (other x l)+max 1 (other x r) := by
  obtain ⟨d,hd⟩ := h.left.expand
  obtain ⟨e,hr⟩ := h.right.expand
  have := h.base_bounds he hd hr
  have := hd.bounds
  have := hr.bounds
  omega

theorem base_marker_bound (he : Exact n v (run x p++[y]++run x q) w) :
    n ≤ p+q+2 ∧ n ≤ max 2 (other x v+1) := by
  obtain ⟨l,r,s,t,h⟩ := place_exists (Weave.from_insert he.2.1).swap
  have := h.base_upper he
  rw [h.input,other_append,other_reverse]
  omega

theorem Place.base_full_left (h : Place x y p q v w l r s t) (hp : 0 < p)
    (he : Exact (p+q+2) v (run x p++[y]++run x q) w) :
    p+1 ≤ other x l ∧ s.getLast? = l.getLast? := by
  obtain ⟨d,hd⟩ := h.left.expand
  obtain ⟨e,hr⟩ := h.right.expand
  have := h.base_bounds he hd hr
  have := hd.bounds
  have := hr.bounds
  have h₀ : d=p := by omega
  exact ⟨by omega,by simpa using (hd.saturated h₀ [] [] rfl).symm⟩

theorem Place.base_strip (h : Place x y p q v w l r s t) (hy : y ≠ x) (hp : 0 < p)
    (he : Exact (p+q+2) v (run x p++[y]++run x q) w) :
    ∃ a i, l = a++run y i ∧ a.getLast? ≠ some y ∧ p+1 ≤ other x a := by
  generalize hl : l.length = m
  induction m generalizing l r s t with
  | zero =>
    have hh := (h.base_full_left hp he).1
    have hl' := List.length_eq_zero_iff.mp hl
    exact ⟨l,0,by simp,by simp [hl'],hh⟩
  | succ m ih =>
    obtain ⟨hh,hs⟩ := h.base_full_left hp he
    by_cases hn : l.getLast? = some y
    · obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hn
      obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp (hs.trans hn)
      simp at hl
      obtain ⟨c,i,hc,hy',hc'⟩ := ih (h.move_left hy) hl
      exact ⟨c,i+1,by simp [hc,run_end],hy',hc'⟩
    · exact ⟨l,0,by simp,hn,hh⟩

theorem window_of_base_full (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (he : Exact (p+q+2) v (run x p++[y]++run x q) w) : Window x y (p+1) (q+1) v := by
  obtain ⟨l,r,s,t,h⟩ := place_exists (Weave.from_insert he.2.1).swap
  have he' : Exact (q+p+2) v.reverse (run x q++[y]++run x p) w.reverse := by
    simpa [Nat.add_comm p q] using reverse_exact he
  obtain ⟨a,i,ha,h₁,hp⟩ := h.base_strip hy hp he
  obtain ⟨b,j,hb,h₂,hq⟩ := h.flip.base_strip hy hq he'
  exact ⟨a,b,i+j,by simp [h.input,ha,hb,run_add],h₁,h₂,hp,hq⟩

end Hughes.Gap
