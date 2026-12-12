import NoGap.DualTail

/-!
# No gaps with an exceptional letter at either end of the base
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u w : List α} {p d n : Nat}

theorem dual_witness [DecidableEq α] (hxy : x ≠ y)
    (h : Exact n u (run x p++[y]) w) (hd : d+2 < n) :
    Attained u (run x p++[y]) (d+2) := by
  obtain ⟨hp,hs,hh⟩ := base_terminal_bound h
  by_cases ht : u.getLast? = some y
  · have hs' : d+3 ≤ other x u := by
      obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp ht
      have := hh a y ha (Ne.symm hxy)
      omega
    cases p with
    | zero => omega
    | succ p =>
      by_cases he : ∃ a, u = a++[x,y,y]
      · obtain ⟨a,rfl⟩ := he
        have h₀ : d < other x (a++[x]) := by
          simp [other,Ne.symm hxy] at hs' ⊢
          omega
        have hf : ∀ l, (a++[x])++run y 2 ≠ l++x::run y 3 := by
          intro l hl
          have ht : (a++[x])++[y,y] = ((l++[x])++[y])++[y,y] := by
            simpa [run_succ] using hl
          exact hxy (same_last (List.append_cancel_right ht)).1
        simpa [run_succ] using dual_tail hxy (by decide : 0 < 2) hf
          (p:=p) (by omega : d ≤ p) h₀
      · obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp ht
        have hf : ∀ l, a++run y 1 ≠ l++x::run y 2 := by
          intro l hl
          exact he ⟨l,hl⟩
        have h₀ : d < other x a := by
          simp [other,Ne.symm hxy] at hs'
          omega
        exact dual_tail hxy (by decide : 0 < 1) hf (by omega : d ≤ p) h₀
  · exact dual_end ht (by omega : d+1 ≤ p) (by omega)

theorem base_terminal_interval (h : Attained u (run x p++[y]) n) :
    ∀ k, 0 < k → k ≤ n → Attained u (run x p++[y]) k := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [← run_end] at h ⊢
    exact one_common_interval
      (fun _ _ ha _ _ hb => (run_mem ha).trans (run_mem hb).symm) h
  intro k hk hkn
  by_cases he : k = n
  · subst k
    exact h
  obtain ⟨w,hw⟩ := h
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact one_attained _ _
    | succ k => exact dual_witness hxy hw (by omega)

theorem base_initial_interval (h : Attained u ([y]++run x p) n) :
    ∀ k, 0 < k → k ≤ n → Attained u ([y]++run x p) k := by
  intro k hk hkn
  have h' : Attained u.reverse (run x p++[y]) n := by simpa using h.reverse
  simpa using (base_terminal_interval h' k hk hkn).reverse

end Hughes.Gap
