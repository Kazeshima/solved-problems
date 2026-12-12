import Singleton.Pattern

/-!
# Consequences of touching the middle change of phase

A first run reaching the middle break must start by H. A second run
reaching it must leave at most J letters of the base. The reason is that
an interior inserted run brings its own length-p copy of T.
-/

namespace Hughes.Pattern

structure Gaps (p H J K D : Nat) : Prop where
  lengths : H+p ≤ K ∧ J+p ≤ D ∧ J ≤ K ∧ H ≤ D
  k_gap : K = J ∨ J+p ≤ K
  d_gap : D = H ∨ H+p ≤ D

variable {α : Type} {u v w : List α} {f : Nat → Option α}
  {p q H J K D i y r x : Nat} (m : Pattern u v w f p q H J K D)
  (g : Gaps p H J K D) (s : Split u v w i y r)
include m g s

theorem first_bound (hx : Defect f p q x) (h : H+K-p+x < i+r) :
    i ≤ H ∧ H+x < r := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hi := s.cuts
  have h₀ := m.touch s (m.left_break hx) (by omega)
  have he : i ≤ H+x := by omega
  by_cases h₁ : i ≤ H
  · omega
  exfalso
  apply m.period (q+i-H) (by omega) (by omega)
  intro t ht
  have h' := s.first (by omega) (by omega) t (by omega)
  rw [m.band₂ _ (by omega) (by omega),m.left _ (by omega),
    show q+(i+t) = H+(q+i-H+t) by omega,m.sH] at h'
  exact h'

theorem second_bound (hx : Defect f p q x) (h : y+r ≤ H+K+x) :
    v.length-y ≤ J ∧ r ≤ H-p+x ∧ r+J < u.length := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hi := s.cuts
  have h₀ := m.touch s (m.right_break hx) (by omega)
  have he : H+K+D-p+x < y+u.length := by omega
  by_cases h₁ : v.length-y ≤ J
  · omega
  exfalso
  let δ := y+u.length-(H+K+D-p)
  have hδ : δ = y+u.length-(H+K+D-p) := rfl
  apply m.period δ (by omega) (by omega)
  intro t ht
  have h' := s.second (by omega) (by omega) (u.length-p+t) (by omega) (by omega)
  have st := ((m.sH.add m.sK).add m.sD).sub (m.sp.add m.sp) (by omega)
  rw [m.band₃ _ (by omega) (by omega),m.last t ht,
    show y+(u.length-p+t) = H+K+D-(p+p)+(δ+t) by omega,st] at h'
  exact h'

theorem middle_left (hx : Defect f p q x) (h : H+K-p+x < i+r)
    (hmax : ∀ t, Defect f p q t → t ≤ x) : i = 0 := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hi := m.first_bound g s hx h
  apply Classical.byContradiction
  intro hn
  apply m.inserted_break hx
  rw [← s.first (by omega) (by omega) _ (by omega),
      ← s.first (by omega) (by omega) _ (by omega)]
  by_cases h₁ : H ≤ i+(H-p+x)
  · rw [m.band₂ _ h₁ (by omega),m.band₂ _ (by omega) (by omega),
      show q+(i+(H-p+x+p)) = p+(q+(i+(H-p+x))) by omega,m.sp]
  · rw [m.band₁ _ (by omega),m.band₂ _ (by omega) (by omega),
      show i+(H-p+x) = H-p+(i+x) by omega,m.sH.sub m.sp (by omega),
      show q+(i+(H-p+x+p)) = H+(q+(i+x)) by omega,m.sH]
    apply Classical.byContradiction
    intro ht
    have := hmax (i+x) ⟨by omega,Ne.symm ht⟩
    omega

theorem middle_right (hx : Defect f p q x) (h : y+r ≤ H+K+x)
    (hmin : ∀ t, Defect f p q t → x ≤ t) : y = v.length := by
  have hb := m.border x hx
  have hm := m.shape
  have hg := g.lengths
  have hy := m.second_bound g s hx h
  have hs := s.stop
  apply Classical.byContradiction
  intro hn
  apply m.inserted_break hx
  rw [← s.second (by omega) (by omega) _ (by omega) (by omega),
      ← s.second (by omega) (by omega) _ (by omega) (by omega)]
  have sb := (m.sH.add m.sK).add m.sD
  rw [m.band₃ _ (by omega) (by omega)]
  by_cases h₁ : y+(H-p+x+p) < H+K+D
  · rw [m.band₃ _ (by omega) h₁,
      show y+(H-p+x+p) = p+(y+(H-p+x)) by omega,m.sp]
  · let δ := x-(v.length-y)
    have hδ : δ = x-(v.length-y) := rfl
    rw [m.band₄ _ (by omega) (by omega),show y+(H-p+x) = H+K+D-p+δ by omega,
      sb.sub m.sp (by omega),show q+(y+(H-p+x+p)) = H+K+D+(q+δ) by omega,sb]
    apply Classical.byContradiction
    intro ht
    have := hmin δ ⟨by omega,Ne.symm ht⟩
    omega

end Hughes.Pattern
