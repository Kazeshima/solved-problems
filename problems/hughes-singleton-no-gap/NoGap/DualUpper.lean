import NoGap.Marker

/-!
# Upper bounds with a terminal marker in the base

Reversing the source roles changes the cost. The first non-x letter
in the inserted prefix can start a run at no additional cost, and the
part after the base marker costs at most one more.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {d p n : Nat}

namespace Expansion
variable [DecidableEq α]

private theorem attach (h : Expansion x v w p d) (q : List α) :
    ∃ j, j ≤ d ∧ j ≤ other x v ∧ Insert (j+1) (q++v) (run x p) (q++w) := by
  induction h generalizing q with
  | last a p =>
    exact ⟨0,by omega,by omega,by simpa [run_add] using one [] (run x p) (q++run x a)⟩
  | @gap v w p d a b z hz h ih =>
    cases b with
    | zero =>
      obtain ⟨j,h₁,h₂,hw⟩ := ih (q++run x a++[z])
      refine ⟨j,by omega,?_,by simpa using hw⟩
      simp [other,hz]
      omega
    | succ b =>
      obtain ⟨j,h₁,h₂,hw⟩ := ih (run x a++[z])
      refine ⟨j+1,by simp [occupied]; omega,?_,?_⟩
      · simp [other,hz]
        omega
      have hh := Insert.step [] q (prepend_base hw (run x (b+1)))
      rw [run_add x a, run_swap x a,run_add x (b+1)]
      simpa using hh

theorem dual_slots (h : Expansion x v w p d) :
    ∃ j, j ≤ d+1 ∧ j ≤ max 1 (other x v) ∧ Insert j v (run x p) w := by
  cases h with
  | last a p =>
    exact ⟨1,by omega,by omega,by simpa [run_add] using one [] (run x p) (run x a)⟩
  | @gap v w p d a b z hz h =>
    obtain ⟨j,h₁,h₂,hw⟩ := h.attach (run x a++[z])
    refine ⟨j+1,by omega,?_,?_⟩
    · simp [other,hz]
      omega
    rw [run_add x a,run_swap x a,run_add x b]
    simpa using prepend_base hw (run x b)

end Expansion

theorem append_base (h : Insert n u v w) (r : List α) :
    Insert n u (v++r) (w++r) := by
  induction h with
  | zero => exact Insert.zero _
  | step a b _ ih => simpa only [List.append_assoc] using Insert.step a b ih

theorem append_tail (h : Insert n u v w) (y : α) (r : List α) :
    Insert (n+1) (u++r) (v++[y]) (w++[y]++r) := by
  simpa using append_group (append_base h [y]) r []

theorem base_terminal_bound [DecidableEq α] (h : Exact n u (run x p++[y]) w) :
    n ≤ p+2 ∧ n ≤ max 2 (other x u + 1) ∧
    ∀ a z, u = a++[z] → z ≠ x → n ≤ max 2 (other x u) := by
  obtain ⟨l,r,s,t,rfl,rfl,hl,hr⟩ := (Weave.from_insert h.2.1).swap.marker
    (a:=run x p) (x:=y) (b:=[]) (by simp)
  have he := hr.empty_left
  subst t
  obtain ⟨d,hd⟩ := hl.expand
  obtain ⟨j,h₁,h₂,hh⟩ := hd.dual_slots
  have hh' := hd.bounds
  have ht := h.2.2 _ (Nat.succ_pos j) (append_tail hh y r)
  rw [other_append]
  refine ⟨by omega,by omega,?_⟩
  intro a z ha hz
  by_cases hem : r = []
  · subst r
    simp only [List.append_nil] at h
    cases j with
    | zero =>
      cases hh
      simp at ha
    | succ j =>
      have := h.2.2 _ (Nat.succ_pos j) (append_base hh [y])
      omega
  · obtain ⟨b,t,rfl⟩ := last_split r (by
      have : r.length ≠ 0 := fun h => hem (List.length_eq_zero_iff.mp h)
      omega)
    rw [← List.append_assoc] at ha
    obtain rfl := (same_last ha).1
    simp [other,hz]
    omega

end Hughes.Gap
