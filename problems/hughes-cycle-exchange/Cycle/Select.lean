import Cycle.Triple

/-!
# Selecting three consecutive turns
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

theorem span_next (ha : step h x = true) (hn : x ≤ n)
    (hh : cost h x + 1 < turns n h) : ∃ y, y ≤ n ∧ Span h x y := by
  have he : ∃ t, x < t ∧ t ≤ n ∧ step h t = true := by
    apply Classical.byContradiction
    intro hz
    have hc := cost_eq h (show x+1 ≤ n+1 by omega) (by
      intro i hi hj
      cases hb : step h i
      · rfl
      exact False.elim (hz ⟨i,hi,by omega,hb⟩))
    unfold turns at hh
    rw [hc,cost,ha,bit_true] at hh
    omega
  obtain ⟨y,⟨hxy,hy,hstep⟩,hmin⟩ := firstCut he
  refine ⟨y,hy,hxy,ha,hstep,?_⟩
  intro i hi hj
  cases hb : step h i
  · rfl
  have := hmin i ⟨hi,by omega,hb⟩
  omega

theorem span_prev (ha : step h y = true) (hh : 0 < cost h y) : ∃ x, Span h x y := by
  have he : ∃ t, t < y ∧ step h t = true := by
    apply Classical.byContradiction
    intro hz
    have hc := cost_eq h (Nat.zero_le y) (by
      intro i _ hj
      cases hb : step h i
      · rfl
      exact False.elim (hz ⟨i,hj,hb⟩))
    rw [hc,cost] at hh
    omega
  obtain ⟨x,⟨hxy,hstep⟩,hmax⟩ := lastCut y he (fun i hi => Nat.le_of_lt hi.1)
  refine ⟨x,hxy,hstep,ha,?_⟩
  intro i hi hj
  cases hb : step h i
  · rfl
  have := hmax i ⟨hj,hb⟩
  omega

theorem Span.extend (hw : Span h x y) (hy : y ≤ n) (hr : 3 ≤ turns n h) :
    (∃ z, Triple n h x y z) ∨ ∃ t, Triple n h t x y := by
  by_cases hn : cost h y + 1 < turns n h
  · obtain ⟨z,hz,hnext⟩ := span_next hw.last hy hn
    exact Or.inl ⟨z,hw,hnext,hz⟩
  have := hw.count
  obtain ⟨t,hprev⟩ := span_prev hw.first (by omega)
  exact Or.inr ⟨t,hprev,hw,hy⟩

theorem turn_triple (hi : i ≤ n) (ha : step h i = true) (hr : 3 ≤ turns n h) :
    ∃ x y z, Triple n h x y z ∧ x ≤ i ∧ i ≤ z := by
  by_cases hn : cost h i + 1 < turns n h
  · obtain ⟨y,hy,hnext⟩ := span_next ha hi hn
    rcases hnext.extend hy hr with ⟨z,hz⟩ | ⟨x,hx⟩
    · exact ⟨_,_,_,hz,Nat.le_refl _,Nat.le_trans (Nat.le_of_lt hnext.lt) (Nat.le_of_lt hz.right.lt)⟩
    · exact ⟨_,_,_,hx,Nat.le_of_lt hx.left.lt,Nat.le_of_lt hx.right.lt⟩
  obtain ⟨x,hprev⟩ := span_prev ha (by omega)
  rcases hprev.extend hi hr with ⟨z,hz⟩ | ⟨t,ht⟩
  · exact ⟨_,_,_,hz,Nat.le_of_lt hprev.lt,Nat.le_of_lt hz.right.lt⟩
  · exact ⟨_,_,_,ht,Nat.le_trans (Nat.le_of_lt ht.left.lt) (Nat.le_of_lt hprev.lt),Nat.le_refl _⟩

theorem any_triple (hr : 3 ≤ turns n h) : ∃ x y z, Triple n h x y z := by
  have ht : ∃ i, i ≤ n ∧ step h i = true := by
    apply Classical.byContradiction
    intro hn
    have he := cost_eq h (Nat.zero_le (n+1)) (by
      intro i _ hi
      cases ha : step h i
      · rfl
      exact False.elim (hn ⟨i,by omega,ha⟩))
    unfold turns at hr
    rw [he,cost] at hr
    omega
  obtain ⟨i,hi,ha⟩ := ht
  obtain ⟨x,y,z,ht,_⟩ := turn_triple hi ha hr
  exact ⟨x,y,z,ht⟩

theorem Triple.outside_step (_ht : Triple n h x y z) (hi : i < x ∨ z < i) :
    step (swap h x y z) i = step h i :=
  step_congr (swap_out h x y z _ (by omega)) (swap_out h x y z _ (by omega))

theorem Triple.sole (ht : Triple n h x y z) (hi : x ≤ i) (hj : i ≤ z)
    (hs : step (swap h x y z) i = true) : i = middle x y z := by
  by_cases he : i = x
  · subst i; rw [ht.swapped_left] at hs; contradiction
  by_cases he' : i = z
  · subst i; rw [ht.swapped_right] at hs; contradiction
  by_cases hlt : i < middle x y z
  · rw [ht.swapped_first.steady (by omega : x < i) hlt] at hs; contradiction
  by_cases hgt : middle x y z < i
  · rw [ht.swapped_last.steady hgt (by omega : i < z)] at hs; contradiction
  omega

end Hughes.Cycle
