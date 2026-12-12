import NoGap.ExpansionBound

/-!
# Forcing a terminal marker

A final y in the output is forced to be inserted if v has no final
y. The same holds for an output ending xy when both sources end in
y and v ends yy. With exactly one terminal y in the base, we allow
either order of the two final y's.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {v w : List α} {m : Mask α} {p d : Nat}

def Forced (x y : α) (v w : List α) :=
  v.getLast? ≠ some y ∨
    (∃ t, v = t++[y,y]) ∧ (∃ t, w = t++[x]) ∧ x ≠ y

private theorem forced_bound (h : Expansion x v w p d) (hf : Forced x y v w)
    (hu : ins m = run x p++[y]) (hv : base m = v) (hw : showWord m = w++[y]) :
    d+1 ≤ starts false m := by
  obtain ⟨l,c,rfl,hl⟩ := mask_last hw
  cases c with
  | true =>
    have hu' : ins l = run x p := by simpa [ins] using hu
    have hv' : base l = v := by simpa [base] using hv
    exact h.lower hl hv' (fun z hz => run_mem (hu' ▸ hz)) (by simp [ins])
  | false =>
    have hu' : ins l = run x p++[y] := by simpa [ins] using hu
    have hv' : base l ++ [y] = v := by simpa [base] using hv
    rcases hf with hn|⟨⟨t,rfl⟩,⟨a,rfl⟩,hne⟩
    · exact False.elim (hn (by rw [← hv']; simp))
    have hh : base l = t++[y] := List.append_cancel_right (by simpa using hv')
    have hw' := mask_weave l
    rw [hu',hh,hl] at hw'
    rcases hw'.last_source with ⟨_,he,_⟩|⟨_,he,_⟩ <;>
      exact False.elim (hne (same_last he).1.symm)

theorem Expansion.forced_exact (h : Expansion x v w p d) (hf : Forced x y v w) :
    Exact (d+1) (run x p++[y]) v (w++[y]) := by
  refine ⟨Nat.succ_pos _,by simpa using h.slots y [],?_⟩
  intro j _ hj
  obtain ⟨m,hu,hv,hw,hc⟩ := insert_mask hj
  exact Nat.le_trans (forced_bound h hf hu hv hw) hc

private theorem pair_bound (h : Expansion x v w p d) (ht : v.getLast? ≠ some y)
    (hne : x ≠ y) (hu : ins m = run x p++[y])
    (hv : base m = v++[y]) (hw : showWord m = w++[y]++[y]) :
    d+1 ≤ starts false m := by
  obtain ⟨l,c,rfl,hl⟩ := mask_last hw
  cases c with
  | false =>
    have hu' : ins l = run x p++[y] := by simpa [ins] using hu
    have hv' : base l = v := by simpa [base] using hv
    rw [starts_cut]
    simpa [starts] using forced_bound h (Or.inl ht) hu' hv' hl
  | true =>
    obtain ⟨a,b,rfl,ha⟩ := mask_last hl
    cases b with
    | true =>
      have hh : ins a++[y] = run x p :=
        List.append_cancel_right (by simpa [ins] using hu)
      exact False.elim (hne (run_mem (n:=p) (x:=x) (z:=y) (by rw [← hh]; simp)).symm)
    | false =>
      have hu' : ins a = run x p := by simpa [ins] using hu
      have hv' : base a = v := by simpa [base] using hv
      rw [List.append_assoc]
      exact h.lower ha hv' (fun z hz => run_mem (hu' ▸ hz)) (by simp [ins])

theorem Expansion.pair_exact (h : Expansion x v w p d) (ht : v.getLast? ≠ some y)
    (hne : x ≠ y) : Exact (d+1) (run x p++[y]) (v++[y]) (w++[y]++[y]) := by
  refine ⟨Nat.succ_pos _,h.slots y [y],?_⟩
  intro j _ hj
  obtain ⟨m,hu,hv,hw,hc⟩ := insert_mask hj
  exact Nat.le_trans (pair_bound h ht hne hu hv hw) hc

end Hughes.Gap
