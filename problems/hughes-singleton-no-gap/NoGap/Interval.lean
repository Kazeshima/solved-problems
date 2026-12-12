import NoGap.Slides
import NoGap.Transfer

/-!
# No gaps for sources with disjoint transitions

The inverse exchange is covered by replacing b with its complement.
Consequently the minimum positive slot count changes by at most one.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r : Mask α} {u v w : List α} {b : Bool} {i j k n : Nat}

theorem adjacent (hd : Apart u v)
    (hu : ins (l++(b,x)::(!b,y)::r) = u) (hv : base (l++(b,x)::(!b,y)::r) = v)
    (h : Insert i u v (showWord (l++(b,x)::(!b,y)::r))) :
    ∃ j, 0 < j ∧ j ≤ i+1 ∧ Insert j u v (showWord (l++(!b,y)::(b,x)::r)) := by
  obtain ⟨m,hm₁,hm₂,hm₀,hc⟩ := insert_mask h
  have he : Same (l++(b,x)::(!b,y)::r) m :=
    ⟨hm₀.symm,hu.trans hm₁.symm,hv.trans hm₂.symm⟩
  obtain ⟨p,hp,hk⟩ := slide_transfer he (by rw [hu,hv]; exact hd)
  have hp₁ : ins p = u := by rw [← hp.left,← hu]; cases b <;> simp [ins]
  have hp₂ : base p = v := by rw [← hp.right,← hv]; cases b <;> simp [base]
  have hh := mask_insert p
  rw [hp₁,hp₂,← hp.word] at hh
  by_cases hz : 0 < starts false p
  · exact ⟨_,hz,by omega,hh⟩
  · rw [show starts false p = 0 by omega] at hh
    have hh' : ∀ {s t z : List α}, Insert 0 s t z → Insert 1 s t z := by
      intro s t z ha
      cases ha
      simpa using one [] t []
    exact ⟨1,by omega,by omega,hh' hh⟩

theorem adjacent_bound (hd : Apart u v)
    (hu : ins (l++(b,x)::(!b,y)::r) = u) (hv : base (l++(b,x)::(!b,y)::r) = v)
    (h : Exact i u v (showWord (l++(b,x)::(!b,y)::r)))
    (h' : Exact j u v (showWord (l++(!b,y)::(b,x)::r))) :
    j ≤ i + 1 := by
  obtain ⟨_,hp,hq,hw⟩ := adjacent hd hu hv h.2.1
  exact Nat.le_trans (h'.2.2 _ hp hw) hq

private def Below (u v : List α) (k : Nat) (m : Mask α) : Prop :=
  ins m = u ∧ base m = v ∧ ∃ i, 0 < i ∧ i < k ∧ Insert i u v (showWord m)

private theorem below_closed (hd : Apart u v) (ha : ¬ Attained u v k) :
    ShiftClosed (Below u v k) := by
  rintro l r x y ⟨hu,hv,i,_,hi,hw⟩
  refine ⟨?_,?_,?_⟩
  · simpa [ins] using hu
  · simpa [base] using hv
  obtain ⟨j,hj,hij,hj'⟩ := adjacent (b:=true) hd hu hv hw
  by_cases hlt : j < k
  · exact ⟨j,hj,hlt,hj'⟩
  obtain rfl : j = k := by omega
  apply Classical.byContradiction
  intro hn
  apply ha
  refine ⟨_,hj,hj',?_⟩
  intro z hz hzw
  by_cases hle : j ≤ z
  · exact hle
  exact False.elim (hn ⟨z,hz,by omega,hzw⟩)

theorem apart_interval (hd : Apart u v) (h : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k := by
  intro k hk hkn
  by_cases h₁ : k = 1
  · subst k
    exact one_attained u v
  apply Classical.byContradiction
  intro ha
  obtain ⟨w,hw⟩ := h
  obtain ⟨m,hm₁,hm₂,hm₀,_⟩ := insert_mask hw.2.1
  have hs : Below u v k (ink true (ins m)++ink false (base m)) := by
    rw [hm₁,hm₂]
    exact ⟨by simp [ins],by simp [base],1,by omega,by omega,by simpa using one [] v u⟩
  obtain ⟨_,_,j,hj,hlt,hj'⟩ := (below_closed hd ha).all m hs
  rw [hm₀] at hj'
  have := hw.2.2 _ hj hj'
  omega

theorem one_common_interval
    (hd : ∀ a ∈ u, a ∈ v → ∀ b ∈ u, b ∈ v → a = b) (h : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k :=
  apart_interval (one_common hd) h

end Hughes.Gap
