import Marker.Place

/-!
# An exact criterion for attaining the length of the inserted word

Once an expansion has p charged gaps, any longer compatible expansion
by p letters must have spent all p of them by the end of that prefix.
This allows a maximal run of y's in the base to guard the marker.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a b s t l r u v w : List α}
  {p q d e i : Nat} [DecidableEq α]

def Window (x y : α) (p q : Nat) (v : List α) :=
  ∃ a b i, v = a++run y i++b.reverse ∧ a.getLast? ≠ some y ∧
    b.getLast? ≠ some y ∧ p ≤ other x a ∧ q ≤ other x b

theorem window_of_full (hy : y ≠ x)
    (he : Exact (p+q+1) (run x p++[y]++run x q) v w) : Window x y p q v := by
  obtain ⟨l,r,s,t,h⟩ := place_exists (Weave.from_insert he.2.1)
  have he' : Exact (q+p+1) (run x q++[y]++run x p) v.reverse w.reverse := by
    simpa [Nat.add_comm p q] using reverse_exact he
  obtain ⟨a,i,ha,h₁,hp⟩ := h.strip hy he
  obtain ⟨b,j,hb,h₂,hq⟩ := h.flip.strip hy he'
  exact ⟨a,b,i+j,by simp [h.input,ha,hb,run_add],h₁,h₂,hp,hq⟩

theorem Expansion.covered (h : Expansion x a s p p) (h' : Weave (run x p) l (s++u))
    (hb : l++r = a++b) : b = u++r := by
  obtain ⟨i,j,c,f,hu,hv,hl,hr⟩ := h'.split (a:=s) (b:=u) rfl
  obtain ⟨hi,hj,hp⟩ := split_run hu.symm
  rw [hi] at hl
  obtain ⟨d,hd⟩ := hl.expand
  rw [hv,List.append_assoc] at hb
  have hh := h.mono hd (u':=f++r) (v':=b) (w':=[]) (s':=[]) hb.symm rfl (Nat.le_refl _)
  have ht := hd.bounds
  have hj' : j=[] := List.length_eq_zero_iff.mp (by omega)
  subst j
  have hu' := hr.empty_left
  have hl' : c.length = a.length := by
    have := h.length
    have := hd.length
    omega
  rw [hu']
  exact List.append_inj_right hb hl' |>.symm

theorem Expansion.limit (h : Expansion x a s p p) (h' : Expansion x l u p d)
    (hb : l++r = a++run y i++b.reverse) (hw : u++y::v = s++run y i++y::t)
    (ht : b.getLast? ≠ some y) : other x u ≤ other x (s++run y i) := by
  by_cases hn : other x (s++run y i) < other x u
  · obtain ⟨z,rfl⟩ := beyond hw.symm hn
    rw [List.append_assoc] at hb
    have hh := h.covered (u:=run y i++y::z) (by simpa using h'.weave) hb
    rw [List.append_assoc] at hh
    have he := List.append_cancel_left hh
    exact False.elim (ht (by rw [← List.head?_reverse,he]; rfl))
  · omega

omit [DecidableEq α] in
theorem Expansion.repeat_letter (h : Expansion x a s p p) (hy : y ≠ x) (i : Nat) :
    Expansion x (a++run y i) (s++run y i) p p := by
  induction i with
  | zero => simpa
  | succ i ih => simpa [run_end] using ih.close rfl hy

theorem full_of_window (hy : y ≠ x) (h : Window x y p q v) :
    Attained (run x p++[y]++run x q) v (p+q+1) := by
  obtain ⟨a,b,i,rfl,ha,hb,hp,hq⟩ := h
  obtain ⟨s,hs⟩ := expand_any x a (Nat.le_refl p) hp
  obtain ⟨t,ht⟩ := expand_any x b (Nat.le_refl q) hq
  have hi := (hs.repeat_letter hy i).join ht y
  refine ⟨_,exact_by_masks hi (Nat.succ_pos _) (Nat.le_refl _) ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,r,u,v,d,e,hv,hw,hl,hr,hle⟩ := marked_lower hm₁ hm₂ hm₀
  have hv' : r++l.reverse = b++run y i++a.reverse := by
    simpa using congrArg List.reverse hv.symm
  have hw₁ : u++y::v.reverse = s++run y i++y::t.reverse := by simpa using hw.symm
  have hw' : v++y::u.reverse = t++run y i++y::s.reverse := by
    have he := congrArg List.reverse hw.symm
    have he' : [y]++run y i = run y i++[y] := run_swap y 1 i
    simpa only [List.reverse_append,run_reverse,List.reverse_reverse,List.reverse_cons,
      List.reverse_nil,List.nil_append,he',List.append_assoc,List.singleton_append]
      using he
  have h₁ := hs.limit hl hv.symm hw₁ hb
  have h₂ := ht.limit hr hv' hw' ha
  have hh := congrArg (other x) hw₁
  simp [other_reverse,other] at hh h₁ h₂
  have hd := hs.mono hl (v':=run y i++b.reverse) (u':=r.reverse)
    (w':=run y i++y::t.reverse) (s':=y::v.reverse)
    (by simpa using hv) (by simpa using hw₁.symm) (by omega)
  have he := ht.mono hr (v':=run y i++a.reverse) (u':=l.reverse)
    (w':=run y i++y::s.reverse) (s':=y::u.reverse)
    (by simpa using hv'.symm) (by simpa using hw'.symm) (by omega)
  omega

theorem full_iff (hy : y ≠ x) :
    Attained (run x p++[y]++run x q) v (p+q+1) ↔ Window x y p q v :=
  ⟨fun ⟨_,he⟩ => window_of_full hy he,full_of_window hy⟩

end Hughes.Gap
