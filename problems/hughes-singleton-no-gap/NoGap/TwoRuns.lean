import NoGap.Aligned
import NoGap.Interval

/-!
# Any two words of at most two constant runs each

A shared nonconstant transition fixes the orientation of both words.
All other orientations fall under the disjoint-transition theorem.
-/

namespace Hughes.Gap
variable {α : Type} {x y a b : α} {u v : List α} {n : Nat}

theorem Ordered.edge (h : Ordered x y u) (he : Edge a b u) (hne : a ≠ b) :
    x = a ∧ y = b := by
  obtain ⟨l,r,rfl⟩ := he
  have ha := h.binary a (by simp)
  have hb := h.binary b (by simp)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact False.elim (hne rfl)
  · exact ⟨rfl,rfl⟩
  · have hh : Ordered b a ((l++[a])++b::r) := by simpa using h
    exact False.elim (hh.after_y (Ne.symm hne) (by simp) (by simp))
  · exact False.elim (hne rfl)

theorem two_runs_interval (hu : Ordered x y u) (hv : Ordered a b v)
    (h : Attained u v n) : ∀ k, 0 < k → k ≤ n → Attained u v k := by
  by_cases hd : Apart u v
  · exact apart_interval hd h
  have he : ∃ c d, Edge c d u ∧ Edge c d v ∧ c ≠ d := by
    apply Classical.byContradiction
    intro hn
    apply hd
    intro c d h₁ h₂
    apply Classical.byContradiction
    exact fun hcd => hn ⟨c,d,h₁,h₂,hcd⟩
  obtain ⟨c,d,h₁,h₂,hcd⟩ := he
  obtain ⟨rfl,rfl⟩ := hu.edge h₁ hcd
  obtain ⟨rfl,rfl⟩ := hv.edge h₂ hcd
  obtain ⟨_,_,rfl⟩ := hu
  obtain ⟨_,_,rfl⟩ := hv
  exact aligned_interval hcd h

end Hughes.Gap
