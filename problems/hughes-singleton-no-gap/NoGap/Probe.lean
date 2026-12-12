import NoGap.Shape

/-!
# Probing the base

If two slots add no output, separate the last inserted letter by a
factor of the base. A disagreement at the right end of this factor
forces a single insertion to start on its right-hand side.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a b L R u v : List α} {c d : Nat}

/-- The two-slot test without outer contexts has an exact commutation
criterion for each cut in the base. -/
theorem bare (h : Stalled (a++b) v) :
    ∃ p q, v = p++q ∧ a++p = p++a ∧ q++b = b++q := by
  have hw : Insert 2 (a++b) v (a++v++b) := by simpa using two [] v [] a b
  obtain ⟨p,q,hv,he⟩ := as_one (h _ hw)
  have he' : (a++p)++(q++b) = (p++a)++(b++q) := by
    rw [hv] at he
    simpa only [List.append_assoc] using he
  have hl : (a++p).length = (p++a).length := by simp [Nat.add_comm]
  exact ⟨p,q,hv,List.append_inj_left he' hl,List.append_inj_right he' hl⟩

private theorem right_cut (h : Stalled (a++[y]) (L++b++[z]++R)) (hne : y ≠ z) :
    ∃ p q, 0 < p.length ∧ b++[z]++R = p++q ∧
      a++b++[z]++[y]++R = p++(a++[y])++q := by
  have ht : Insert 2 (a++[y]) (L++b++[z]++R) (L++a++b++[z]++[y]++R) := by
    simpa only [List.append_assoc] using two L (b++[z]) R a [y]
  obtain ⟨s,t,hv,hw⟩ := as_one (h _ ht)
  have hv' : s++t = L++(b++[z]++R) := by simpa only [List.append_assoc] using hv.symm
  by_cases hs : s.length ≤ L.length
  · obtain ⟨e,he,ht'⟩ := extend_right hv' hs
    have ha : L++a++b++[z]++[y] = s++(a++[y])++e++b++[z] := by
      apply List.append_cancel_right (bs:=R)
      rw [ht'] at hw
      simpa only [List.append_assoc] using hw
    exact False.elim (hne (same_last ha).1)
  obtain ⟨p,hp,hq⟩ := extend_right hv'.symm (by omega)
  have hh := congrArg List.length hp
  rw [List.length_append] at hh
  refine ⟨p,t,by omega,hq,?_⟩
  apply List.append_cancel_left (as:=L)
  rw [hp] at hw
  simpa only [List.append_assoc] using hw

private theorem same_start (h : Stalled ((x::a)++[y]) (L++b++[z]++R)) (hne : y ≠ z) :
    (b++[z]).head? = some x := by
  obtain ⟨p,q,hp,hv,hw⟩ := right_cut h hne
  cases p with
  | nil => simp at hp
  | cons t p =>
    have hv' := congrArg List.head? hv
    have hw' := congrArg List.head? hw
    have ht : x = t := by simpa using hw'
    cases b <;> simpa [ht] using hv'

theorem Stalled.ordered (h : Stalled ((x::a)++[y]) v) : Ordered x y v := by
  by_cases hxy : x = y
  · have hh : v = run x v.length := by
      apply uniform
      intro z hz
      obtain ⟨L,R,he⟩ := List.mem_iff_append.mp hz
      have hv : v = L++[]++[z]++R := by simp [he]
      rw [hv] at h
      by_cases hy : y = z
      · exact hy.symm.trans hxy.symm
      simpa using same_start h hy
    exact ⟨v.length,0,by simpa using hh⟩
  apply ordered_of_no_yx
  · intro z hz
    obtain ⟨L,R,he⟩ := List.mem_iff_append.mp hz
    have hv : v = L++[]++[z]++R := by simp [he]
    rw [hv] at h
    by_cases hy : y = z
    · exact Or.inr hy.symm
    exact Or.inl (by simpa using same_start h hy)
  · intro l r he
    have hv : v = l++[y]++[x]++r := by simp [he]
    rw [hv] at h
    exact hxy (by simpa using (same_start h (Ne.symm hxy)).symm)

theorem tail_commutation (h : Stalled (a++[y]) (run x c++run y d))
    (hxy : x ≠ y) (hc : 0 < c) : ∃ n, a++([x]++run y n) = ([x]++run y n)++a := by
  cases c with
  | zero => omega
  | succ c =>
    have h' : Stalled (a++[y]) (run x c++[]++[x]++run y d) := by
      simpa only [List.append_nil,run_end] using h
    obtain ⟨p,q,hp,hv,hw⟩ := right_cut h' (Ne.symm hxy)
    cases p with
    | nil => simp at hp
    | cons t p =>
      change x::run y d = t::(p++q) at hv
      obtain ⟨rfl,hq⟩ := List.cons.inj hv
      obtain ⟨he,_,_⟩ := split_run hq.symm
      have ha : a++[x]++[y]++p = (x::p)++(a++[y]) := by
        apply List.append_cancel_right (bs:=q)
        rw [hq] at hw
        simpa only [List.nil_append,List.append_nil,List.append_assoc] using hw
      have hs : [y]++p = p++[y] := by
        rw [he]
        exact run_swap y 1 p.length
      refine ⟨p.length,?_⟩
      rw [← he]
      apply List.append_cancel_right (bs:=[y])
      rw [List.append_assoc _ [y] p,hs] at ha
      simpa only [List.append_assoc,List.singleton_append,List.cons_append] using ha

theorem head_commutation (h : Stalled ([x]++b) (run x c++run y d))
    (hxy : x ≠ y) (hd : 0 < d) : ∃ n, b++(run x n++[y]) = (run x n++[y])++b := by
  have h' : Stalled (b.reverse++[x]) (run y d++run x c) := by
    simpa only [List.reverse_append,run_reverse,List.reverse_cons,List.reverse_nil,List.nil_append] using h.reverse
  obtain ⟨n,he⟩ := tail_commutation h' (Ne.symm hxy) hd
  refine ⟨n,?_⟩
  simpa only [List.reverse_append,run_reverse,List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_reverse] using
    congrArg List.reverse he.symm

end Hughes.Gap
