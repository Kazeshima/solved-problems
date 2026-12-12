import NoGap.Probe

/-!
# Necessity for a two-letter base

Two tests with a single separating letter force an isolated first or
last letter in the inserted word. An additional test using the whole
base forces the sharp length comparison.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a b : List α} {p q c d : Nat}

theorem isolated_end (h : Stalled ((x::a)++[y]) (run x c++run y d))
    (hxy : x ≠ y) (hc : 0 < c) (hd : 0 < d) :
    (∃ i, 0 < i ∧ (x::a)++[y] = run x i++[y]) ∨
    (∃ j, 0 < j ∧ (x::a)++[y] = [x]++run y j) := by
  obtain ⟨i,hi⟩ := tail_commutation h hxy hc
  have h' : Stalled ([x]++(a++[y])) (run x c++run y d) := by
    simpa only [List.singleton_append,List.cons_append] using h
  obtain ⟨j,hj⟩ := head_commutation h' hxy hd
  cases i with
  | zero =>
    have he := commute_letter (x:=x) (u:=x::a) (by simpa using hi)
    exact Or.inl ⟨(x::a).length,by simp,congrArg (fun z => z++[y]) he⟩
  | succ i =>
    cases j with
    | zero =>
      have he := commute_letter (x:=y) (u:=a++[y]) (by simpa using hj)
      exact Or.inr ⟨(a++[y]).length,by simp,by rw [← he]; rfl⟩
    | succ j =>
      cases a with
      | nil =>
        have : y = x := by simpa [run_succ] using congrArg List.head? hj
        exact False.elim (hxy this.symm)
      | cons t a =>
        have he : t = y := by simpa [run_succ] using congrArg (fun z => z.tail.head?) hi
        have he' : t = x := by simpa [run_succ] using congrArg List.head? hj
        exact False.elim (hxy (he'.symm.trans he))

private theorem run_prefix (hxy : x ≠ y)
    (h : run x p++y::a = run x q++b) :
    q ≤ p ∧ b = run x (p-q)++y::a := by
  induction q generalizing p with
  | zero => exact ⟨by omega,by simpa using h.symm⟩
  | succ q ih =>
    cases p with
    | zero =>
      have : y = x := by simpa [run_succ] using congrArg List.head? h
      exact False.elim (hxy this.symm)
    | succ p =>
      rw [run_succ,run_succ,List.cons_append,List.cons_append] at h
      have hh := ih (List.cons.inj h).2
      exact ⟨by omega,by rw [Nat.succ_sub_succ_eq_sub]; exact hh.2⟩

private theorem run_comparison (hxy : x ≠ y)
    (h : run x p++y::a = run x q++y::b) : p = q := by
  have h₁ := (run_prefix hxy h).1
  have h₂ := (run_prefix hxy h.symm).1
  omega

private theorem tail_product {r : Nat} (hxy : x ≠ y) (hq : 0 < q)
    (h : (run x r++run y (d+1))++(run x q++[y]) =
      (run x q++[y])++(run x r++run y (d+1))) : r = q ∧ d = 0 := by
  have hr : r = q := by
    apply run_comparison (a:=run y d++(run x q++[y])) (b:=run x r++run y (d+1)) hxy
    simpa only [run_succ y d,List.append_assoc,List.cons_append,List.nil_append] using h
  refine ⟨hr,?_⟩
  cases d with
  | zero => rfl
  | succ d =>
    cases q with
    | zero => omega
    | succ q =>
      have he : x = y := by
        have hh := congrArg (fun z => z.reverse.tail.head?) h
        simp only [List.reverse_append,run_reverse,List.reverse_cons,List.reverse_nil,
          List.nil_append] at hh
        simpa [run_succ] using hh
      exact False.elim (hxy he)

theorem terminal_lengths (h : Stalled (run x p++[y]) (run x c++run y d))
    (hxy : x ≠ y) (hp : 1 < p) (hd : 0 < d) : p ≤ c+1 ∧ d = 1 := by
  cases p with
  | zero => omega
  | succ p =>
    cases d with
    | zero => omega
    | succ d =>
      have h' : Stalled ([x]++(run x p++[y])) (run x c++run y (d+1)) := by
        simpa only [run_succ x p,List.cons_append,List.singleton_append] using h
      obtain ⟨l,r,hv,hl,hr⟩ := bare h'
      have hl' := commute_letter hl.symm
      have hv' : run x c++y::run y d = run x l.length++r := by
        rw [← hl']
        simpa only [run_succ y d] using hv
      obtain ⟨hs,he⟩ := run_prefix hxy hv'
      rw [he,← run_succ y d] at hr
      have ht := tail_product hxy (by omega : 0 < p) hr
      omega

theorem terminal_shape (h : Stalled (run x p++[y]) (run x c++run y d))
    (hxy : x ≠ y) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) :
    Shape (run x p++[y]) (run x c++run y d) := by
  by_cases he : p = 1
  · subst p
    exact Shape.pair _ _ hxy _ _ hc hd
  obtain ⟨hs,rfl⟩ := terminal_lengths h hxy (by omega) hd
  exact Shape.terminal _ _ hxy _ _ (by omega) hc hs

theorem initial_shape (h : Stalled ([x]++run y q) (run x c++run y d))
    (hxy : x ≠ y) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d) :
    Shape ([x]++run y q) (run x c++run y d) := by
  by_cases he : q = 1
  · subst q
    exact Shape.pair _ _ hxy _ _ hc hd
  have h' : Stalled (run y q++[x]) (run y d++run x c) := by
    simpa only [List.reverse_append,run_reverse,List.reverse_cons,List.reverse_nil,
      List.nil_append] using h.reverse
  obtain ⟨hs,rfl⟩ := terminal_lengths h' (Ne.symm hxy) (by omega) hc
  exact Shape.initial _ _ hxy _ _ (by omega) hd hs

end Hughes.Gap
