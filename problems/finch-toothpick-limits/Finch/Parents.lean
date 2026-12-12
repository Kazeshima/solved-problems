import Finch.Doubling

/-! Each noninitial point has exactly one older neighbor. -/

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G) {x d e : G} {n : ℕ}

def Older (x d : G) := ∃ i, x+d ∈ L.active i ∧ x ∉ L.active i

theorem older_opp (h : L.Older x d) : ¬L.Older (x+d) (-d) := by
  rintro ⟨i,hi,hu⟩
  rw [add_neg_cancel_right] at hi
  obtain ⟨j,hj,hv⟩ := h
  rcases Nat.le_total i j with he | he
  · exact hv (L.active_mono he hi)
  · exact hu (L.active_mono he hj)

theorem older_root (h : L.Older x d) : x ≠ 0 := by
  rintro rfl
  obtain ⟨i,_,hx⟩ := h
  exact hx (L.origin i)

theorem older_iff (hx : L.New n x) : L.Older x d ↔ x+d ∈ L.active n := by
  refine ⟨?_,fun hd => ⟨n,hd,hx.2⟩⟩
  rintro ⟨i,hi,h⟩
  by_cases ht : i ≤ n
  · exact L.active_mono ht hi
  · exact (h (L.active_mono (by omega : n+1 ≤ i) hx.1)).elim

theorem has_parent (h : x ∈ L.active n) (ho : x ≠ 0) :
    ∃! d, d ∈ L.dirs ∧ L.Older x d := by
  obtain ⟨i,_,hi⟩ := L.first_time h ho
  simp only [L.older_iff hi]
  exact L.fresh_parent hi.1 hi.2

theorem older_child (hx : x ∈ L.active n) (ho : L.Older x d) :
    x+d ∈ L.active n := by
  obtain ⟨i,hi,hu⟩ := L.first_time hx (L.older_root ho)
  exact L.active_mono hi.le ((L.older_iff hu).mp ho)

theorem adjacent_order (hx : x ∈ L.active n) (hd : d ∈ L.dirs)
    (hy : x+d ∈ L.active n) : L.Older x d ∨ L.Older (x+d) (-d) := by
  by_cases ho : x = 0
  · subst x
    refine .inr ⟨0,by rw [add_neg_cancel_right]; exact L.origin _,?_⟩
    change 0+d ≠ 0
    simpa using L.no_self hd
  obtain ⟨i,_,hi⟩ := L.first_time hx ho
  by_cases h : x+d ∈ L.active i
  · exact .inl ⟨i,h,hi.2⟩
  · refine .inr ⟨i+1,by rw [add_neg_cancel_right]; exact hi.1,?_⟩
    intro ht
    exact L.apart hi hd ⟨ht,h⟩

end Finch.Lattice
