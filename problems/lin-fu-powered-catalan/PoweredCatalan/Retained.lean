import PoweredCatalan.Accounting

/-! Any threshold coming from the left-hand units sees just their
unary marks. The final virtual merge contributes a mark only when
these units are absent. -/

namespace PoweredCatalan
open Op Finset
variable {M d x : ℕ} {a : Word} {w s t : Trace}

theorem flag_tail (i b r u : ℕ) :
    flag (join i b (r+u)) = flag (join i b r) := by
  cases i <;> cases b <;> rfl

namespace Weave

theorem boundary_marks (h : Weave t s w) (ha : Alphabet M (x :: labels w)) :
    flags x w = flags x s := by
  rw [flags_lt (fun i hi => (ha.cons.2.1 i hi).le),
      flags_lt (fun i hi => (ha.cons.2.1 i (h.parts.subRight.subset hi)).le)]

theorem retained (h : Weave t s w) (ha : Alphabet M (labels w))
    (hd : d ∈ labels s) : flags d w = flags d s := by
  induction h with
  | nil => simp at hd
  | first => simp at hd
  | birth x h ih =>
    simp only [flags,flag,Bool.false_eq_true,false_and,if_false]
    rcases List.mem_cons.mp hd with rfl|e
    · exact h.boundary_marks ha
    · exact ih ha.cons.2.2 e
  | @right x i b r t s w h hv ih =>
    have hn : s ≠ [] := by intro e; simp [e] at hd
    simp [flags,flag_other i b r (mt width_zero.mp hn),ih ha.cons.2.2 hd]
  | left x i b r h hv ih =>
    rw [flags,flags,flag_tail]
    rcases List.mem_cons.mp hd with rfl|e
    · rw [h.boundary_marks ha]
    · rw [ih ha.cons.2.2 e]

theorem final_stop (h : Weave t s w) (ha : Alphabet M (labels w))
    (hn : s ≠ []) : stop M w = stop M s := by
  have he := open_has_leaf (ha.sub h.parts.subRight) h.valid.2.1 hn
  rw [(h.easy M).2.2.2,min_eq_right (h.admissible ha _ he).le]

theorem final_marks (h : Weave t s w) (ha : Alphabet M (x :: labels w))
    (ht : width 1 t = 1) :
    flags (stop M w) (close x w) =
      if s = [] then insert x (flags (stop M t) t) else flags (stop M s) s := by
  have hx := stop_lt ha
  have hv := h.sizes
  by_cases hn : s = []
  · subst s
    rw [h.same] at hv hx ⊢
    simp [close,flags,ht,rootStep,flag,hx]
  · have hh : width 1 w - 1 ≠ 0 := by
      have hh := mt (width_zero (s:=s)).mp hn
      omega
    have hu : flag (rootStep (width 1 w)) = false := by
      unfold rootStep
      cases he : width 1 w - 1 with
      | zero => contradiction
      | succ _ => rfl
    simp only [close,flags,hu,Bool.false_eq_true,false_and,if_false,if_neg hn]
    rw [h.final_stop ha.cons.2.2 hn]
    exact h.retained ha.cons.2.2
      (open_has_leaf (ha.cons.2.2.sub h.parts.subRight) h.valid.2.1 hn)

end Weave
end PoweredCatalan
