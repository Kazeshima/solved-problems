import NoGap.DualWitness

/-!
# Resolving the ambiguous terminal run

The output will end in x followed by r+1 copies of y. If the
inserted word does not itself have that suffix, the unique base y
must lie in the final run. All base x's are then in the prefix.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {p d r s : Nat} {m : Mask α}

private theorem terminal_run (hxy : x ≠ y) (hs : 0 < s)
    (h : v++run y s = run x p++[y]) : s = 1 ∧ v = run x p := by
  cases s with
  | zero => omega
  | succ s =>
    rw [run_end,← List.append_assoc] at h
    have hh := List.append_cancel_right h
    cases s with
    | zero => exact ⟨rfl,by simpa using hh⟩
    | succ s =>
      exact False.elim (hxy (run_mem (n:=p) (x:=x) (z:=y)
        (by rw [← hh,run_succ]; simp)).symm)

private theorem before_run (hxy : x ≠ y) (hr : 0 < r)
    (hf : ∀ l, u++run y r ≠ l++x::run y (r+1))
    (hu : ins m = u++run y r) (hv : base m = run x p++[y])
    (hw : showWord m = w++x::run y (r+1)) :
    ∃ a b, m = a++b ∧ showWord a = w++[x] ∧ ins a = u ∧ base a = run x p ∧ ins b ≠ [] := by
  obtain ⟨l,b,c,rfl,hl,hb⟩ := mask_focus hw
  let a := l++[(c,x)]
  have he : l++(c,x)::b = a++b := by simp [a]
  rw [he] at hu hv ⊢
  have he₁ : ins a++ins b = u++run y r := by simpa [ins] using hu
  have he₂ : base a++base b = run x p++[y] := by simpa [base] using hv
  have hh := mask_weave b
  rw [hb] at hh
  obtain ⟨hi,hj,hk⟩ := hh.run_output
  have hs : 0 < (base b).length := by
    by_cases hn : base b = []
    · rw [hn,List.append_nil] at he₂
      rw [hn,List.length_nil,Nat.add_zero] at hk
      rw [hk] at hi
      cases c with
      | false =>
        have ht : base l ++ [x] = run x p++[y] := by simpa [a,base] using he₂
        exact False.elim (hxy (same_last ht).1)
      | true =>
        apply False.elim
        apply hf (ins l)
        rw [← he₁,hi]
        simp [a,ins]
    · have h₀ : (base b).length ≠ 0 := fun h => hn (List.length_eq_zero_iff.mp h)
      omega
  obtain ⟨hs',ha⟩ := terminal_run hxy hs
    (v:=base a) (p:=p) (by rwa [← hj])
  have ht : (ins b).length = r := by omega
  rw [ht] at hi
  rw [hi] at he₁
  refine ⟨a,b,rfl,by simp [a,hl],List.append_cancel_right he₁,ha,?_⟩
  intro hn
  rw [hn,List.length_nil] at ht
  omega

theorem dual_tail [DecidableEq α] (hxy : x ≠ y) (hr : 0 < r)
    (hf : ∀ l, u++run y r ≠ l++x::run y (r+1))
    (hp : d ≤ p) (hu : d < other x u) :
    Attained (u++run y r) (run x (p+1)++[y]) (d+2) := by
  obtain ⟨w,h⟩ := free_first x u hp hu
  obtain ⟨j,hj,_,hh⟩ := h.expansion.extra_last.dual_slots
  refine ⟨_,exact_by_masks (append_tail hh y (run y r)) (Nat.succ_pos (d+1)) (by omega) ?_⟩
  intro m hm₁ hm₂ hm₀
  have hw : showWord m = w++x::run y (r+1) := by
    rw [run_succ]
    simpa using hm₀
  obtain ⟨a,b,rfl,ha,he,hv,hb⟩ := before_run hxy hr hf hm₁ hm₂ hw
  exact h.lower (m:=a) (t:=1) ha he (fun z hz => run_mem (hv ▸ hz)) (Or.inr ⟨rfl,hb⟩)

end Hughes.Gap
