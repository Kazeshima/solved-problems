import SemiBaxter.TraceRuns

/-! Rising edges in position order. -/

namespace SemiBaxter.Trace

abbrev Edge := ℕ × ℕ

def rises : Word → List Edge
  | [] => []
  | [_] => []
  | x :: y :: w => if x < y then (x,y) :: rises (y :: w) else rises (y :: w)

variable {a b : Word} {w : Blocks} {x y : ℕ} {e f : Edge}

theorem separate_singleton (hb : Good (y :: b)) :
    separate [x] (y :: b) ↔ x < y := by
  constructor
  · intro h
    exact h.2.2 x (.head _) y (.head _)
  · intro h
    have hh := (List.pairwise_cons.mp hb.2).1
    simp only [separate, ne_eq, List.cons_ne_nil, not_false_eq_true,
      List.mem_singleton, forall_eq, true_and, List.forall_mem_cons]
    exact ⟨h,fun j hj => lt_trans h (hh j hj)⟩

theorem rises_runs (a : Word) : (runs a).flatMap rises = rises a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hv := runs_valid a
    have hf := flatten_runs a
    rw [runs]
    generalize runs a = s at ih hv hf ⊢
    subst a
    cases s with
    | nil => rfl
    | cons b s =>
      obtain ⟨gb,_⟩ := valid_cons.mp hv
      cases b with
      | nil => exact False.elim (gb.1 rfl)
      | cons y b =>
        rw [List.flatten_cons,List.cons_append] at ih
        rw [List.flatMap_cons] at ih
        rw [List.flatten_cons, List.cons_append, addLetter, separate_singleton gb]
        by_cases h : x < y
        · rw [if_pos h, List.flatMap_cons, rises, if_pos h, rises, if_pos h,
            List.cons_append, ih]
        · rw [if_neg h,List.flatMap_cons,List.flatMap_cons,rises,List.nil_append,
            rises,if_neg h,ih]

theorem rises_flat (hv : Valid w) (hn : Normal separate w) :
    rises w.flatten = w.flatMap rises := by
  rw [← rises_runs w.flatten, recover hv hn]

theorem ends_mem (h : e ∈ rises a) : e.1 ∈ a ∧ e.2 ∈ a := by
  induction a with
  | nil => simp [rises] at h
  | cons i a ih =>
    cases a with
    | nil => simp [rises] at h
    | cons j a =>
      have hm : e = (i,j) ∨ e ∈ rises (j :: a) := by
        rw [rises] at h
        split at h
        · exact List.mem_cons.mp h
        · exact .inr h
      rcases hm with rfl | hm
      · simp
      · exact ⟨.tail _ (ih hm).1,.tail _ (ih hm).2⟩

theorem ordered_rises (h : a.Pairwise (· < ·)) :
    (rises a).Pairwise (fun e f => e.2 ≤ f.1) := by
  induction a with
  | nil => simp [rises]
  | cons i a ih =>
    cases a with
    | nil => simp [rises]
    | cons j a =>
      obtain ⟨hi,hj⟩ := List.pairwise_cons.mp h
      rw [rises, if_pos (hi j (.head _)), List.pairwise_cons]
      refine ⟨?_,ih hj⟩
      intro q hq
      rcases List.mem_cons.mp (ends_mem hq).1 with hh | hh
      · exact hh.symm.le
      · exact ((List.pairwise_cons.mp hj).1 _ hh).le

/-- Neither edge lies wholly below the other in value. -/
def overlap (e f : Edge) : Prop := e.1 < f.2 ∧ f.1 < e.2

theorem overlap.symm (h : overlap e f) : overlap f e := ⟨h.2,h.1⟩

theorem overlap.distinct (h : overlap e f) (ga : Good a) :
    ¬ [e,f].Sublist (rises a) := by
  intro hs
  have hp := (ordered_rises ga.2).sublist hs
  exact (not_le.mpr h.2) ((List.pairwise_cons.mp hp).1 _ (.head _))

theorem overlap.blocked (h : overlap e f) (hab : separate a b)
    (he : e ∈ rises a) (hf : f ∈ rises b) : False :=
  Nat.lt_asymm h.2 (hab.2.2 _ (ends_mem he).2 _ (ends_mem hf).1)

end SemiBaxter.Trace
