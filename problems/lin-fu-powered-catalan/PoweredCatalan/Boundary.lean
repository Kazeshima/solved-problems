import PoweredCatalan.Assembly

/-! The maximum label of the right-hand factor separates the active
and inactive unary steps of the other factor. -/

namespace PoweredCatalan
open Op Finset
variable {M d x : ℕ} {a : Word} {w s t : Trace}

def high : Word → ℕ
  | [] => 0
  | x::a => max x (high a)

theorem le_high (h : x ∈ a) : x ≤ high a := by
  induction a with
  | nil => simp at h
  | cons y a ih =>
    rw [high]
    rcases List.mem_cons.mp h with e|e
    · exact le_max_of_le_left e.le
    · exact le_max_of_le_right (ih e)

theorem high_mem (h : a ≠ []) : high a ∈ a := by
  induction a with
  | nil => exact (h rfl).elim
  | cons y a ih =>
    rw [high]
    cases a with
    | nil => simp [high]
    | cons z r =>
      rw [max_def]
      split
      · exact .tail _ (ih (by simp))
      · exact .head _

theorem high_test (h : 0 < d) : high a < d ↔ ∀ x ∈ a, x < d := by
  constructor
  · intro hd y hy
    exact lt_of_le_of_lt (le_high hy) hd
  · intro hs
    by_cases hn : a = []
    · subst a; exact h
    · exact hs _ (high_mem hn)

theorem high_perm {a b : Word} (h : a.Perm b) : high a = high b := by
  by_cases hn : a = []
  · subst a
    rw [h.symm.eq_nil]
  · have hb : b ≠ [] := fun he => hn ((he ▸ h : a.Perm []).eq_nil)
    exact le_antisymm (le_high (h.mem_iff.mp (high_mem hn)))
      (le_high (h.mem_iff.mpr (high_mem hb)))

theorem flags_lt (h : ∀ i ∈ labels w, x ≤ i) : flags x w = ∅ := by
  ext y
  simp only [Finset.not_mem_empty,iff_false]
  intro hy
  exact (not_le_of_gt (flags_mem.mp hy).1) (h _ (List.mem_toFinset.mp (flags_subset _ _ hy)))

theorem labels_ne : labels s ≠ [] ↔ s ≠ [] := by simp [labels]

theorem low_mono (h : x ≤ d) (w : Trace) :
    (flags d w).filter (· < x) = flags x w := by
  ext i
  simp only [mem_filter,flags_mem]
  constructor
  · exact fun g => ⟨g.2,g.1.2⟩
  · exact fun g => ⟨⟨lt_of_lt_of_le g.1 h,g.2⟩,g.1⟩

theorem open_has_leaf (ha : Alphabet M (labels s)) (hs : Walk 0 s) (hn : s ≠ []) :
    stop M s ∈ labels s := by
  induction s with
  | nil => exact (hn rfl).elim
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    rw [stop]
    split
    · rw [min_eq_left (stop_lt ha).le]; exact .head _
    next ho =>
      have hh : s ≠ [] := by
        intro he
        subst s
        cases o with
        | leaf => exact ho rfl
        | join i b r => simpa [width,Fits] using hs.2
      exact .tail _ (ih ha.cons.2.2 hs.1 hh)

namespace Weave

theorem above (h : Weave t s w) (ha : Alphabet M (x :: labels w)) (hn : s ≠ []) :
    x < high (labels s) :=
  ha.cons.2.1 _ (h.parts.subRight.subset (high_mem (labels_ne.mpr hn)))

theorem flags_high (h : Weave t s w) (ha : Alphabet M (x :: labels w)) :
    flags (high (x::labels s)) t = flags (high (labels s)) t := by
  by_cases hn : s = []
  · subst s
    rw [high,labels_nil,high,max_eq_left (Nat.zero_le _)]
    rw [flags_lt (fun i hi => (ha.cons.2.1 i (h.parts.subLeft.subset hi)).le)]
    exact (flags_lt (fun _ _ => Nat.zero_le _)).symm
  · rw [high,max_eq_right (h.above ha hn).le]

theorem same (h : Weave t [] w) : w = t := by
  have hh : ∀ v, Weave t v w → v = [] → w = t := by
    clear h
    intro v hv
    induction hv with
    | nil => intro; rfl
    | first _ _ ih => intro; rw [ih rfl]
    | birth _ _ _ => simp
    | right _ _ _ _ _ _ ih =>
      intro e
      rw [ih e,e]
      simp [width]
    | left _ _ _ _ _ _ _ => simp
  exact hh [] h rfl

end Weave
end PoweredCatalan
