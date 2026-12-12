import Marker.Select

/-!
# Placing the exceptional letter

Place records the two unary shuffles after cutting at the inserted
marker. Any such placement gives an upper bound on the degree. At
degree p+q+1 both outward charges are saturated.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r s t v w : List α} {p q n : Nat}

structure Place (x y : α) (p q : Nat) (v w l r s t : List α) : Prop where
  input : v = l++r.reverse
  output : w = s++y::t.reverse
  left : Weave (run x p) l s
  right : Weave (run x q) r t

theorem place_exists (h : Weave (run x p++[y]++run x q) v w) :
    ∃ l r s t, Place x y p q v w l r s t := by
  obtain ⟨l,r,s,t,rfl,rfl,hl,hr⟩ := h.marker rfl
  exact ⟨l,r.reverse,s,t.reverse,by simp,by simp,hl,by simpa using hr.reverse⟩

theorem Place.flip (h : Place x y p q v w l r s t) :
    Place x y q p v.reverse w.reverse r l t s :=
  ⟨by simp [h.input],by simp [h.output],h.right,h.left⟩

theorem reverse_exact {u : List α} (h : Exact n u v w) :
    Exact n u.reverse v.reverse w.reverse := by
  exact ⟨h.1,reverse_insert h.2.1,fun j hj he =>
    h.2.2 _ hj (by simpa using reverse_insert he)⟩

theorem Place.bound (h : Place x y p q v w l r s t)
    (he : Exact n (run x p++[y]++run x q) v w)
    {d e : Nat} (hd : Expansion x l s p d) (hr : Expansion x r t q e) :
    n ≤ d+e+1 := by
  apply he.2.2 _ (Nat.succ_pos _)
  rw [h.input,h.output]
  simpa using hd.join hr y

variable [DecidableEq α]

theorem marker_bound (he : Exact n (run x p++[y]++run x q) v w) :
    n ≤ p+q+1 ∧ n ≤ other x v+1 := by
  obtain ⟨l,r,s,t,h⟩ := place_exists (Weave.from_insert he.2.1)
  obtain ⟨d,hd⟩ := h.left.expand
  obtain ⟨e,hr⟩ := h.right.expand
  have hh := h.bound he hd hr
  have := hd.bounds
  have := hr.bounds
  rw [h.input,other_append,other_reverse]
  omega

theorem Place.full_left (h : Place x y p q v w l r s t)
    (he : Exact (p+q+1) (run x p++[y]++run x q) v w) :
    p ≤ other x l ∧ s.getLast? = l.getLast? := by
  obtain ⟨d,hd⟩ := h.left.expand
  obtain ⟨e,hr⟩ := h.right.expand
  have hh := h.bound he hd hr
  have := hd.bounds
  have := hr.bounds
  have hp : d=p := by omega
  exact ⟨by omega,by simpa using (hd.saturated hp [] [] rfl).symm⟩

omit [DecidableEq α] in
theorem Place.move_left (h : Place x y p q v w (l++[y]) r (s++[y]) t)
    (hy : y ≠ x) : Place x y p q v w l (r++[y]) s (t++[y]) := by
  have hl : Weave (run x p) l s := by
    rcases h.left.last_source with ⟨a,ha,_⟩|⟨a,ha,hh⟩
    · exact False.elim (hy (run_mem (n:=p) (by rw [ha]; simp)))
    obtain rfl := List.append_cancel_right ha
    exact hh
  exact ⟨by simp [h.input],by simp [h.output],hl,(h.right.swap.concat y).swap⟩

theorem Place.strip (h : Place x y p q v w l r s t) (hy : y ≠ x)
    (he : Exact (p+q+1) (run x p++[y]++run x q) v w) :
    ∃ a i, l = a++run y i ∧ a.getLast? ≠ some y ∧ p ≤ other x a := by
  generalize hl : l.length = m
  induction m generalizing l r s t with
  | zero =>
    have hp := (h.full_left he).1
    have hl' := List.length_eq_zero_iff.mp hl
    exact ⟨l,0,by simp,by simp [hl'],hp⟩
  | succ m ih =>
    obtain ⟨hp,hs⟩ := h.full_left he
    by_cases hn : l.getLast? = some y
    · obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hn
      obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp (hs.trans hn)
      simp at hl
      obtain ⟨c,i,hc,hy',hc'⟩ := ih (h.move_left hy) hl
      exact ⟨c,i+1,by simp [hc,run_end],hy',hc'⟩
    · exact ⟨l,0,by simp,hn,hp⟩

end Hughes.Gap
