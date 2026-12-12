import Singleton.Bounds

/-!
# Excluding short representations

The two extreme defects cannot be covered by the same run. If a
contact forces a cut to the boundary, a whole copy of T in the
middle base segment gives a forbidden phase.
-/

namespace Hughes.Pattern

variable {α : Type} {u v w : List α} {f : Nat → Option α}
  {p q H J K D i y r x : Nat} (m : Pattern u v w f p q H J K D)

  (g : Gaps p H J K D)
include m g

theorem exclude_first (s : Split u v w i y r) (hx : Defect f p q x)
    (hmax : ∀ t, Defect f p q t → t ≤ x) (h : H+K-p+x < i+r) : False := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hr := s.size
  have hi := m.middle_left g s hx h hmax
  have hk : K = J := by have := g.k_gap; omega
  have he : H+K+D-p+x < y+u.length := by
    have := m.touch s (m.right_break hx) (by omega)
    omega
  apply m.period (H+K-r) (by omega) (by omega)
  intro t ht
  have h' := s.middle (H+K-r+t) (by omega) (by omega)
  rw [m.base _ (by have := s.stop; omega),show r+(H+K-r+t) = H+K+t by omega,
    m.band₃ _ (by omega) (by omega),m.sH.add m.sK] at h'
  exact h'.symm

theorem exclude_second (s : Split u v w i y r) (hx : Defect f p q x)
    (hmin : ∀ t, Defect f p q t → x ≤ t) (h : y+r ≤ H+K+x) : False := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hy := m.middle_right g s hx h hmin
  have hd : D = H := by have := g.d_gap; omega
  have he : i ≤ H+x := by
    have := m.touch s (m.left_break hx) (by omega)
    omega
  apply m.period (q+r) (by omega) (by omega)
  intro t ht
  have st := (m.sH.add m.sK).sub (m.sp.add m.sp) (by omega)
  have h' := s.middle (H+K-(p+p)+t) (by omega) (by omega)
  rw [m.base _ (by omega),m.band₂ _ (by omega) (by omega),
    show q+(r+(H+K-(p+p)+t)) = H+K-(p+p)+(q+r+t) by omega,st,st] at h'
  exact h'

theorem no_split (s : Split u v w i y r) : False := by
  obtain ⟨a,b,ha,hb,h⟩ := m.endpoints
  have hm := m.shape
  have hg := g.lengths
  have h₁ := m.border a ha
  have h₂ := m.border b hb
  rcases m.touch s (m.mid_break ha) (by omega) with ⟨_,hl⟩|⟨hr,_⟩
  · have hi := m.first_bound g s ha hl
    rcases m.touch s (m.mid_break hb) (by omega) with ⟨_,hf⟩|⟨hs,_⟩
    · exact m.exclude_first g s hb (fun t ht => (h t ht).2) hf
    · have hy := m.second_bound g s hb (by omega)
      omega
  · exact m.exclude_second g s ha (fun t ht => (h t ht).1) (by omega)

theorem no_two (L R : List α) : ¬ Insert 2 u (L++v++R) (L++w++R) := by
  intro h
  obtain ⟨_,_,_,s⟩ := clip_two h
  exact m.no_split g s

end Hughes.Pattern
